module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.BoosterCounting
public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.HittingTimeWindow
public import Papers.arxiv_2606_11992.Inequalities
public import Papers.arxiv_2606_11992.RandomModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.UniformOn
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Existence of Booster Pairs for Good Expanders in `G_{τ_2}`

This module formalizes Lemma 3.17 of arXiv:2606.11992v1
(*On the hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

For every `ε > 0` (generalizing `ε ∈ (0, 1/2]`), there exists `ξ₀ > 0` such that for all
`ξ ∈ (0, ξ₀)`, with high probability every good `(n/10, 2)`-expander `R ≤ G_{τ_2}` with
`e(R) ≤ 5 ξ n log n` admits a booster pair `{e₁, e₂} ⊆ E(G_{τ_2}) \ E(R)`.

## Main declarations

* `Papers.«arxiv-2606.11992».existence_booster_pair`: Lemma 3.17.

## Source correspondence

* `arxiv__1_.tex` (Section 3.4, Lemma 3.17, lines 716–718 and
  764–787).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Analytic Estimates for the Expander Union Bound -/

section AnalyticHelpers

/-- Monotonicity of `x ↦ x * log (M / x)` on `(0, M / e]`. -/
private lemma mul_log_div_mono {M x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hyM : Real.exp 1 * y ≤ M) :
    x * Real.log (M / x) ≤ y * Real.log (M / y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hM : 0 < M := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hy) hyM
  have hlog_ge1 : 1 ≤ Real.log (M / y) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hy).mpr hyM)
  have hlog_yx : Real.log (y / x) ≤ (y - x) / x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have h2 : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  have hxlog_le : x * Real.log (y / x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hlog_yx hx.le
    have h2 : x * ((y - x) / x) = y - x := mul_div_cancel₀ _ hx.ne'
    linarith
  have hlog_sub : Real.log (M / x) - Real.log (M / y) = Real.log (y / x) := by
    rw [← Real.log_div (div_pos hM hx).ne' (div_pos hM hy).ne']
    congr 1
    field_simp [hM.ne', hx.ne', hy.ne']
  have hsplit : y * Real.log (M / y) - x * Real.log (M / x) =
      (y - x) * Real.log (M / y) - x * Real.log (y / x) := by
    linear_combination -x * hlog_sub
  have hyx_nn : 0 ≤ y - x := sub_nonneg.mpr hxy
  nlinarith

/-- Upper bound on `\binom{e(G)}{r} (3 \log n / n)^r` for `1 ≤ r ≤ 5 ξ n \log n`. -/
private lemma choose_mul_prob_pow_le {n r edgeG : ℕ} {ξ : ℝ}
    (hn : 16 ≤ n) (hr : 1 ≤ r)
    (hr_le : r ≤ Nat.floor (5 * ξ * (n : ℝ) * Real.log (n : ℝ)))
    (hξ0 : 0 < ξ) (hξ1 : 5 * ξ ≤ 1)
    (hedgeG : (edgeG : ℝ) ≤ (n : ℝ) ^ 2) :
    (edgeG.choose r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r ≤
      Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    refine Real.log_le_log (Real.exp_pos 2) ?_
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hn_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.exp_pos 1]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let y : ℝ := 5 * ξ * (n : ℝ) * Real.log (n : ℝ)
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hry : (r : ℝ) ≤ y := (Nat.cast_le.mpr hr_le).trans (Nat.floor_le hy_pos.le)
  let M : ℝ := 3 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ)
  have hbase_le : Real.exp 1 * (edgeG : ℝ) / (r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) ≤
      M / (r : ℝ) := by
    have hnum : Real.exp 1 * (edgeG : ℝ) * (3 * Real.log (n : ℝ)) ≤
        Real.exp 1 * (n : ℝ) ^ 2 * (3 * Real.log (n : ℝ)) := by gcongr
    have h1 : Real.exp 1 * (edgeG : ℝ) / (r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) =
        (Real.exp 1 * (edgeG : ℝ) * (3 * Real.log (n : ℝ))) / ((r : ℝ) * (n : ℝ)) := by ring
    have h2 : M / (r : ℝ) =
        (Real.exp 1 * (n : ℝ) ^ 2 * (3 * Real.log (n : ℝ))) / ((r : ℝ) * (n : ℝ)) := by
      dsimp only [M]
      field_simp [hr_pos.ne', hn_pos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hyM : Real.exp 1 * y ≤ M := by
    dsimp only [y, M]
    have h1 : Real.exp 1 * (5 * ξ * (n : ℝ) * Real.log (n : ℝ)) =
        (5 * ξ) * (Real.exp 1 * (n : ℝ) * Real.log (n : ℝ)) := by ring
    have h2 : 3 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) =
        3 * (Real.exp 1 * (n : ℝ) * Real.log (n : ℝ)) := by ring
    rw [h1, h2]
    nlinarith [show 0 ≤ Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) by positivity]
  have hdiv_eq : M / y = 3 * Real.exp 1 / (5 * ξ) := by
    dsimp only [M, y]
    field_simp [hξ0.ne', hn_pos.ne', (show Real.log (n : ℝ) ≠ 0 by linarith)]
  have hMr_pos : 0 < M / (r : ℝ) := by dsimp only [M]; positivity
  calc
    (edgeG.choose r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r
        ≤ (Real.exp 1 * (edgeG : ℝ) / (r : ℝ)) ^ r * (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow edgeG hr) (by positivity)
    _ = (Real.exp 1 * (edgeG : ℝ) / (r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ))) ^ r :=
          (mul_pow _ _ r).symm
    _ ≤ (M / (r : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
    _ = Real.exp ((r : ℝ) * Real.log (M / (r : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMr_pos, mul_comm]
    _ ≤ Real.exp (y * Real.log (M / y)) :=
          Real.exp_le_exp.mpr (mul_log_div_mono hr_pos hry hyM)
    _ = Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) := by
          rw [hdiv_eq]
          dsimp only [y]
          ring_nf

/-- Choice of `ξ₀ > 0` small enough that `5 ξ log (3 e / (5 ξ)) ≤ c` for all `ξ ∈ (0, ξ₀)`. -/
private lemma exists_xi_bound {c : ℝ} (hc : 0 < c) :
    ∃ ξ₀ > 0, ξ₀ ≤ 1 / 40 ∧ ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) ≤ c := by
  let ξ₀ : ℝ := min (1 / 40) ((c / 2) ^ 2 / (15 * Real.exp 1))
  refine ⟨ξ₀, lt_min (by norm_num) (by positivity), min_le_left _ _, fun ξ hξ ↦ ?_⟩
  rcases hξ with ⟨hξ_pos, hξ_lt⟩
  have hξ_le : ξ ≤ (c / 2) ^ 2 / (15 * Real.exp 1) := hξ_lt.le.trans (min_le_right _ _)
  let u : ℝ := 3 * Real.exp 1 / (5 * ξ)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
    have hsq : Real.log u = 2 * Real.log (Real.sqrt u) := by
      calc
        Real.log u = Real.log (Real.sqrt u ^ (2 : ℕ)) := by rw [Real.sq_sqrt hu_pos.le]
        _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; norm_num
    have hlin : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)).trans (by linarith)
    linarith
  have hprod_sqrt : 5 * ξ * Real.sqrt u = Real.sqrt (15 * Real.exp 1 * ξ) := by
    have h1 : 5 * ξ = Real.sqrt ((5 * ξ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h1, ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [u]
    field_simp [hξ_pos.ne']
    ring
  have hsqrt_le : Real.sqrt (15 * Real.exp 1 * ξ) ≤ c / 2 := by
    have hmul : 15 * Real.exp 1 * ξ ≤ (c / 2) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hξ_le (show 0 ≤ 15 * Real.exp 1 by positivity)
      have h2 : 15 * Real.exp 1 * ((c / 2) ^ 2 / (15 * Real.exp 1)) = (c / 2) ^ 2 :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  calc
    5 * ξ * Real.log u ≤ 5 * ξ * (2 * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hlog_u (by positivity)
    _ = 2 * (5 * ξ * Real.sqrt u) := by ring
    _ = 2 * Real.sqrt (15 * Real.exp 1 * ξ) := by rw [hprod_sqrt]
    _ ≤ 2 * (c / 2) := by gcongr
    _ = c := by ring

/-- Super-polynomial decay `(n : ℝ) ^ 4 * exp (-c * n * log n) → 0` for any `c > 0`. -/
private lemma tendsto_pow_four_mul_exp_neg_mul_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * Real.exp (-c * (n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℝ))⁻¹) atTop (nhds 0) :=
    ((_root_.tendsto_rpow_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (5 / c) + 1))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hceil : Nat.ceil (5 / c) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
  have hcn_ge5 : 5 ≤ c * (n : ℝ) := by
    have h1 : 5 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    linarith [(div_le_iff₀ hc).mp h1]
  have hexp_le : Real.exp (-c * (n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (-5 : ℝ) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc
    (n : ℝ) ^ 4 * Real.exp (-c * (n : ℝ) * Real.log (n : ℝ))
        ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ (-5 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]
          congr 1
          ring
    _ = ((n : ℝ) ^ (1 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le 1

end AnalyticHelpers

/-! ### 2. Conditional Factorization and Single-Expander Janson Bound -/

section SingleExpanderBound

/-- The two-element finset `{a, b}` associated to an unordered pair `s(a, b) : Sym2 α`. -/
private def pairEdges {α : Type*} [DecidableEq α] (p : Sym2 α) : Finset α :=
  Sym2.lift ⟨fun a b ↦ {a, b}, fun a b ↦ Finset.pair_comm a b⟩ p

@[simp]
private lemma pairEdges_mk {α : Type*} [DecidableEq α] (a b : α) :
    pairEdges s(a, b) = {a, b} := rfl

private lemma mem_pairEdges_iff {α : Type*} [DecidableEq α] {x : α} {p : Sym2 α} :
    x ∈ pairEdges p ↔ x ∈ p := by
  induction p using Sym2.ind
  simp

private lemma pairEdges_injective {α : Type*} [DecidableEq α] :
    Function.Injective (pairEdges (α := α)) := by
  intro p₁ p₂ h
  induction p₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction p₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hmem : ∀ x, x ∈ ({a₁, b₁} : Finset α) ↔ x ∈ ({a₂, b₂} : Finset α) :=
        Finset.ext_iff.mp h
      have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by simpa using (hmem a₁).mp (by simp)
      have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by simpa using (hmem b₁).mp (by simp)
      have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := by simpa using (hmem a₂).mpr (by simp)
      have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := by simpa using (hmem b₂).mpr (by simp)
      simp only [Sym2.eq_iff]
      rcases ha₁ with rfl | rfl
      · rcases hb₁ with rfl | rfl
        · rcases hb₂ with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hb₁ with rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases ha₂ with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩

private lemma card_pairEdges_union_of_not_disjoint {α : Type*} [DecidableEq α]
    {p₁ p₂ : Sym2 α} {e₁ e₂ f₁ f₂ : α}
    (hp₁ : p₁ = s(e₁, e₂)) (he : e₁ ≠ e₂)
    (hp₂ : p₂ = s(f₁, f₂)) (hf : f₁ ≠ f₂)
    (hne : p₂ ≠ p₁) (hnd : ¬ Disjoint (pairEdges p₁) (pairEdges p₂)) :
    #(pairEdges p₁ ∪ pairEdges p₂) = 3 := by
  have hc₁ : #(pairEdges p₁) = 2 := by rw [hp₁, pairEdges_mk, Finset.card_pair he]
  have hc₂ : #(pairEdges p₂) = 2 := by rw [hp₂, pairEdges_mk, Finset.card_pair hf]
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnd
  have hinter_pos : 1 ≤ #(pairEdges p₁ ∩ pairEdges p₂) :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hui := Finset.card_union_add_card_inter (pairEdges p₁) (pairEdges p₂)
  have hle3 : #(pairEdges p₁ ∪ pairEdges p₂) ≤ 3 := by omega
  have hge3 : 3 ≤ #(pairEdges p₁ ∪ pairEdges p₂) := by
    by_contra hlt
    have heq₁ : pairEdges p₁ = pairEdges p₁ ∪ pairEdges p₂ :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have heq₂ : pairEdges p₂ = pairEdges p₁ ∪ pairEdges p₂ :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hne (pairEdges_injective (heq₂.trans heq₁.symm))
  omega

/-- Conditional probability factorization for `R ≤ G_m` without booster pairs for `R`. -/
private lemma subgraphUniform_contain_and_no_booster_le {W : Type*} [Fintype W] [DecidableEq W]
    {G R : SimpleGraph W} (hRG : R ≤ G) {m : ℕ} (hm : m ≤ edgeCount G) (hRm : edgeCount R ≤ m)
    {B_R : Finset (Sym2 (Sym2 W))}
    (hB_boost : ∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 W, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) :
    (subgraphUniform G m).real
        {H : SimpleGraph W | R ≤ H ∧
          ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} ≤
      (((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) /
          ((edgeCount G).choose m : ℝ)) *
        (ProbabilityTheory.uniformOn
          (((edgeFin G \ edgeFin R).powersetCard (m - edgeCount R) :
            Finset (Finset (Sym2 W))) : Set (Finset (Sym2 W)))).real
          {E' : Finset (Sym2 W) | ∀ p ∈ B_R, ¬ pairEdges p ⊆ E'} := by
  obtain ⟨Q, hQ⟩ : ∃ Q : SimpleGraph W → Prop,
      Q = fun H ↦ R ≤ H ∧ ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H →
        ¬ IsBoosterPair G R e₁ e₂ := ⟨_, rfl⟩
  have hset_eq : {H : SimpleGraph W | R ≤ H ∧
      ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} =
      {H : SimpleGraph W | Q H} := by rw [hQ]
  rw [hset_eq, subgraphUniform_real_eq_card_div G Q]
  classical
  let U : Finset (Sym2 W) := edgeFin G \ edgeFin R
  have hU_card : #U = edgeCount G - edgeCount R :=
    Finset.card_sdiff_of_subset (edgeFin_mono hRG)
  let rhsFin : Finset (Finset (Sym2 W)) :=
    (U.powersetCard (m - edgeCount R)).filter fun E' ↦ ∀ p ∈ B_R, ¬ pairEdges p ⊆ E'
  have hrhs_eq :
      (ProbabilityTheory.uniformOn
        ((U.powersetCard (m - edgeCount R) : Finset (Finset (Sym2 W))) :
          Set (Finset (Sym2 W)))).real
        {E' : Finset (Sym2 W) | ∀ p ∈ B_R, ¬ pairEdges p ⊆ E'} =
      (#rhsFin : ℝ) / ((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) := by
    let S_set : Set (Finset (Sym2 W)) :=
      ((U.powersetCard (m - edgeCount R) : Finset (Finset (Sym2 W))) : Set (Finset (Sym2 W)))
    let T_set : Set (Finset (Sym2 W)) := {E' : Finset (Sym2 W) | ∀ p ∈ B_R, ¬ pairEdges p ⊆ E'}
    have hS_fin : S_set.Finite := Set.toFinite _
    have hcard1 : #hS_fin.toFinset = (edgeCount G - edgeCount R).choose (m - edgeCount R) := by
      have heq : hS_fin.toFinset = U.powersetCard (m - edgeCount R) := by ext E'; simp [S_set]
      rw [heq, Finset.card_powersetCard, hU_card]
    have hcard2 : #(hS_fin.inter_of_left T_set).toFinset = #rhsFin := by
      congr 1; ext E'; simp [S_set, T_set, rhsFin]
    rw [measureReal_def, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply hS_fin.measurableSet,
      Measure.count_apply_finite _ hS_fin,
      Measure.count_apply_finite _ (hS_fin.inter_of_left T_set),
      hcard1, hcard2, mul_comm, ← div_eq_mul_inv, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hrhs_eq]
  have hch_m_pos : (0 : ℝ) < ((edgeCount G).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hch_mr_pos : (0 : ℝ) < ((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [show (((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) /
        ((edgeCount G).choose m : ℝ)) *
        ((#rhsFin : ℝ) / ((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ)) =
      (#rhsFin : ℝ) / ((edgeCount G).choose m : ℝ) by
        rw [mul_comm, div_mul_div_cancel₀ hch_mr_pos.ne']]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hch_m_pos.le
  refine Finset.card_le_card_of_injOn (f := fun H : SimpleGraph W ↦ edgeFin H \ edgeFin R)
    ?_ ?_
  · intro H hH
    obtain ⟨_, hHG, hHm, hQH⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
    rw [hQ] at hQH
    obtain ⟨hRH, hno⟩ := hQH
    rw [Finset.mem_coe]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.sdiff_subset_sdiff (edgeFin_mono hHG) Subset.rfl
    · rw [Finset.card_sdiff_of_subset (edgeFin_mono hRH), ← edgeCount_def, ← edgeCount_def, hHm]
    · intro p hp hsub
      obtain ⟨e₁, e₂, rfl, hbp⟩ := hB_boost p hp
      have he₁ : e₁ ∈ edgeFin H :=
        (Finset.mem_sdiff.mp (hsub (by simp))).1
      have he₂ : e₂ ∈ edgeFin H :=
        (Finset.mem_sdiff.mp (hsub (by simp))).1
      exact hno e₁ e₂ he₁ he₂ hbp
  · intro H₁ h₁ H₂ h₂ heq
    dsimp only at heq
    obtain ⟨_, _, _, hQH₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, _, _, hQH₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    rw [hQ] at hQH₁ hQH₂
    obtain ⟨hRH₁, _⟩ := hQH₁
    obtain ⟨hRH₂, _⟩ := hQH₂
    have hf_eq : edgeFin H₁ = edgeFin H₂ := by
      rw [← Finset.union_sdiff_of_subset (edgeFin_mono hRH₁),
        ← Finset.union_sdiff_of_subset (edgeFin_mono hRH₂), heq]
    ext u v
    have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by rw [hf_eq]
    simpa [mem_edgeFin_iff, mem_edgeSet] using h1

/-- Single-expander upper bound via `choose_sub_both_le_choose_mul_pow` and
`hypergeometric_janson_bound`. -/
private lemma single_expander_janson_bound {W : Type*} [Fintype W] [DecidableEq W]
    {G R : SimpleGraph W} {A B : Finset W} {n : ℕ} {ε ξ C : ℝ}
    (hε0 : 0 < ε) (hC0 : 0 < C) (hn16 : 16 ≤ n) (hξ0 : 0 < ξ) (hξ40 : 5 * ξ ≤ 1 / 8)
    (hlog_xi : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 12) * (n : ℝ) ^ 2)
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε)
    (hR_good : IsGoodExpander G R A B (1 / 10) ξ n)
    {m : ℕ}
    (hm_lo : Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)) ≤ m)
    (hm_hi : m ≤ Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)))
    (hm_le_G : m ≤ edgeCount G)
    {B_R : Finset (Sym2 (Sym2 W))}
    (hB_boost : ∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 W, p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂)
    (hB_card : C * (n : ℝ) ^ 3 ≤ (#B_R : ℝ))
    (hB_deg : ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n) :
    (subgraphUniform G m).real
        {H : SimpleGraph W | R ≤ H ∧
          ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} ≤
      (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
        (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    refine Real.log_le_log (Real.exp_pos 2) ?_
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hn_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith [Real.exp_pos 1]
  by_cases hrm : edgeCount R ≤ m
  · obtain ⟨_, hec_lb, hec_ub⟩ := balanced_bipartite_deg_le_and_edges (V := fun _ ↦ W) hbal hdirac
    have hec_half : (1 / 2) * (n : ℝ) ^ 2 ≤ (edgeCount G : ℝ) := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hec_pos_r : (0 : ℝ) < (edgeCount G : ℝ) := by nlinarith
    have hec_pos : 1 ≤ edgeCount G := by
      by_contra h0
      have : edgeCount G = 0 := by omega
      simp [this] at hec_pos_r
    have hfactor1 :
        ((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) /
          ((edgeCount G).choose m : ℝ) ≤
        (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R := by
      have hch_pos : (0 : ℝ) < ((edgeCount G).choose m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hm_le_G)
      have hch_sub := choose_sub_both_le_choose_mul_pow hec_pos hrm hm_le_G
      have hdiv_pow :
          ((edgeCount G - edgeCount R).choose (m - edgeCount R) : ℝ) /
            ((edgeCount G).choose m : ℝ) ≤
          ((m : ℝ) / (edgeCount G : ℝ)) ^ edgeCount R :=
        (div_le_iff₀ hch_pos).mpr (by simpa [mul_comm] using hch_sub)
      have hm_le_real : (m : ℝ) ≤ (3 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by
        have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) by positivity)
        have hm_cast : (m : ℝ) ≤
            (Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)) : ℝ) :=
          Nat.cast_le.mpr hm_hi
        have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by
          have hprod : (n : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by
            calc
              (n : ℝ) = (2 / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) := by
                field_simp [hn_pos.ne']
              _ ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by
                gcongr
          linarith
        linarith [show (3 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) =
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) +
            (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) by ring]
      have hratio_le : (m : ℝ) / (edgeCount G : ℝ) ≤ 3 * Real.log (n : ℝ) / (n : ℝ) :=
        (div_le_iff₀ hec_pos_r).mpr hm_le_real
      exact hdiv_pow.trans (pow_le_pow_left₀ (by positivity) hratio_le _)
    let U : Finset (Sym2 W) := edgeFin G \ edgeFin R
    have hU_card : #U = edgeCount G - edgeCount R :=
      Finset.card_sdiff_of_subset (edgeFin_mono hR_good.1)
    have hU_card_r : (#U : ℝ) = (edgeCount G : ℝ) - (edgeCount R : ℝ) := by
      rw [hU_card, Nat.cast_sub (edgeCount_mono hR_good.1)]
    have hmU : m - edgeCount R ≤ #U := by omega
    have hBU : ∀ p ∈ B_R, pairEdges p ⊆ U := by
      intro p hp
      obtain ⟨e₁, e₂, rfl, he₁G, he₂G, he₁R, he₂R, _, _⟩ := hB_boost p hp
      intro e he
      simp only [pairEdges_mk, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨he₁G, he₁R⟩
      · exact Finset.mem_sdiff.mpr ⟨he₂G, he₂R⟩
    let q : ℝ := 1 / (24 * Real.log (n : ℝ))
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity
    have hq1 : q ≤ 1 := by
      dsimp only [q]
      rw [div_le_one (by positivity)]
      linarith
    have : Countable W := inferInstance
    have hjanson := hypergeometric_janson_bound U hmU B_R pairEdges hBU hq0 hq1
    dsimp only at hjanson
    obtain ⟨p₀, hp₀_def⟩ : ∃ p₀ : ℝ, ((m - edgeCount R : ℕ) : ℝ) / (#U : ℝ) = p₀ := ⟨_, rfl⟩
    have hp₀_nn : 0 ≤ p₀ := hp₀_def ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp_rw [hp₀_def] at hjanson
    have hR_le_xi : (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ) :=
      hR_good.2.2.2.2.2
    have hU_ge : (5 / 12) * (n : ℝ) ^ 2 ≤ (#U : ℝ) := by linarith
    have hU_pos : (0 : ℝ) < (#U : ℝ) := by nlinarith
    have hU_le : (#U : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (edgeCount R : ℝ) := Nat.cast_nonneg _
      linarith
    have hp₀_lb : Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ p₀ := by
      rw [← hp₀_def]
      have hfl := Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ))
      have hm_ge : (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) - 1 ≤ (m : ℝ) :=
        le_trans hfl.le (Nat.cast_le.mpr hm_lo)
      have h1 : (1 / 2) * (n : ℝ) * Real.log (n : ℝ) ≤
          (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by
        calc
          (1 / 2) * (n : ℝ) * Real.log (n : ℝ)
              = (Real.log (n : ℝ) / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) := by
                field_simp [hn_pos.ne']
          _ ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) := by gcongr
      have hR_le_eighth : (edgeCount R : ℝ) ≤ (1 / 8) * (n : ℝ) * Real.log (n : ℝ) := by
        have h1' : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤
            (1 / 8) * (n : ℝ) * Real.log (n : ℝ) := by
          have : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith
        linarith
      have h1_le_eighth : (1 : ℝ) ≤ (1 / 8) * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      have hnum_ge : (1 / 4) * (n : ℝ) * Real.log (n : ℝ) ≤ ((m - edgeCount R : ℕ) : ℝ) := by
        rw [Nat.cast_sub hrm]
        linarith
      calc
        Real.log (n : ℝ) / (4 * (n : ℝ))
            = ((1 / 4) * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by
              field_simp [hn_pos.ne']
        _ ≤ ((m - edgeCount R : ℕ) : ℝ) / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ ((m - edgeCount R : ℕ) : ℝ) / (#U : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU_pos hU_le
    have hp₀_ub : p₀ ≤ 6 * Real.log (n : ℝ) / (n : ℝ) := by
      rw [← hp₀_def]
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) by positivity)
      have hm_cast : (m : ℝ) ≤
          (Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)) : ℝ) :=
        Nat.cast_le.mpr hm_hi
      have h2 : (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ) ≤
          2 * (n : ℝ) * Real.log (n : ℝ) := by
        calc
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)
              ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
          _ = 2 * (n : ℝ) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, div_eq_iff hn_pos.ne']; ring
      have h1_le_half : (1 : ℝ) ≤ (1 / 2) * (n : ℝ) * Real.log (n : ℝ) := by
        nlinarith only [hn_ge16, hlog_ge2]
      have hnum_le : ((m - edgeCount R : ℕ) : ℝ) ≤ (5 / 2) * (n : ℝ) * Real.log (n : ℝ) := by
        rw [Nat.cast_sub hrm]
        have h0R : (0 : ℝ) ≤ (edgeCount R : ℝ) := Nat.cast_nonneg _
        linarith only [hceil, hm_cast, h2, h1_le_half, h0R]
      calc
        ((m - edgeCount R : ℕ) : ℝ) / (#U : ℝ)
            ≤ ((5 / 2) * (n : ℝ) * Real.log (n : ℝ)) / ((5 / 12) * (n : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hU_ge
        _ = 6 * Real.log (n : ℝ) / (n : ℝ) := by
              rw [div_eq_div_iff (by positivity) hn_pos.ne']; ring
    have hμ_eq : (∑ p ∈ B_R, p₀ ^ #(pairEdges p)) = (#B_R : ℝ) * p₀ ^ 2 := by
      have hterm : ∀ p ∈ B_R, p₀ ^ #(pairEdges p) = p₀ ^ 2 := by
        intro p hp
        obtain ⟨e₁, e₂, rfl, _, _, _, _, hne, _⟩ := hB_boost p hp
        rw [pairEdges_mk, Finset.card_pair hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hμ_ge : (C / 16) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (#B_R : ℝ) * p₀ ^ 2 := by
      calc
        (C / 16) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
            = (C * (n : ℝ) ^ 3) * (Real.log (n : ℝ) / (4 * (n : ℝ))) ^ 2 := by
              field_simp [hn_pos.ne']
              ring
        _ ≤ (#B_R : ℝ) * p₀ ^ 2 := by
              have hsq : (Real.log (n : ℝ) / (4 * (n : ℝ))) ^ 2 ≤ p₀ ^ 2 :=
                pow_le_pow_left₀ (by positivity) hp₀_lb 2
              exact mul_le_mul hB_card hsq (by positivity) (Nat.cast_nonneg _)
    obtain ⟨Δ_val, hΔ_def⟩ : ∃ Δ_val : ℝ,
        (∑ p₁ ∈ B_R, ∑ p₂ ∈ B_R,
          if p₂ ≠ p₁ ∧ ¬ Disjoint (pairEdges p₁) (pairEdges p₂) then
            p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂)
          else 0) = Δ_val := ⟨_, rfl⟩
    rw [hμ_eq, hΔ_def] at hjanson
    have hΔ_le : Δ_val ≤ (#B_R : ℝ) * (4 * (n : ℝ)) * p₀ ^ 3 := by
      rw [← hΔ_def]
      have hinner : ∀ p₁ ∈ B_R,
          (∑ p₂ ∈ B_R,
            if p₂ ≠ p₁ ∧ ¬ Disjoint (pairEdges p₁) (pairEdges p₂) then
              p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂)
            else 0) ≤ (4 * (n : ℝ)) * p₀ ^ 3 := by
        intro p₁ hp₁
        obtain ⟨e₁, e₂, hp₁_eq, he₁G, he₂G, _, _, he₁₂, _⟩ := hB_boost p₁ hp₁
        let S₁ := B_R.filter fun p₂ ↦ p₂ ≠ p₁ ∧ ¬ Disjoint (pairEdges p₁) (pairEdges p₂)
        have hsum_filt :
            (∑ p₂ ∈ B_R,
              if p₂ ≠ p₁ ∧ ¬ Disjoint (pairEdges p₁) (pairEdges p₂) then
                p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂)
              else 0) =
            ∑ p₂ ∈ S₁, p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂) := by
          rw [Finset.sum_filter]
        rw [hsum_filt]
        have hterm3 : ∀ p₂ ∈ S₁, p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂) = p₀ ^ 3 := by
          intro p₂ hp₂
          obtain ⟨hp₂B, hne, hnd⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨f₁, f₂, hp₂_eq, _, _, _, _, hf₁₂, _⟩ := hB_boost p₂ hp₂B
          rw [card_pairEdges_union_of_not_disjoint hp₁_eq he₁₂ hp₂_eq hf₁₂ hne hnd]
        rw [Finset.sum_congr rfl hterm3, Finset.sum_const, nsmul_eq_mul]
        have hS₁_sub : S₁ ⊆ (B_R.filter fun p₂ ↦ e₁ ∈ p₂) ∪ (B_R.filter fun p₂ ↦ e₂ ∈ p₂) := by
          intro p₂ hp₂
          obtain ⟨hp₂B, _, hnd⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨e, he_p₁, he_p₂⟩ := Finset.not_disjoint_iff.mp hnd
          rw [hp₁_eq, pairEdges_mk, Finset.mem_insert, Finset.mem_singleton] at he_p₁
          rw [mem_pairEdges_iff] at he_p₂
          rcases he_p₁ with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp₂B, he_p₂⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp₂B, he_p₂⟩)
        have hS₁_card : #S₁ ≤ 4 * n := by
          refine (Finset.card_le_card hS₁_sub).trans ((Finset.card_union_le _ _).trans ?_)
          have h1 := hB_deg e₁ he₁G
          have h2 := hB_deg e₂ he₂G
          omega
        have hS₁_real : (#S₁ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hS₁_card
        exact mul_le_mul_of_nonneg_right hS₁_real (pow_nonneg hp₀_nn 3)
      calc
        (∑ p₁ ∈ B_R, ∑ p₂ ∈ B_R,
            if p₂ ≠ p₁ ∧ ¬ Disjoint (pairEdges p₁) (pairEdges p₂) then
              p₀ ^ #(pairEdges p₁ ∪ pairEdges p₂)
            else 0) ≤ ∑ _p₁ ∈ B_R, (4 * (n : ℝ)) * p₀ ^ 3 := Finset.sum_le_sum hinner
        _ = (#B_R : ℝ) * ((4 * (n : ℝ)) * p₀ ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (#B_R : ℝ) * (4 * (n : ℝ)) * p₀ ^ 3 := by ring
    have hexp_le :
        -q * ((#B_R : ℝ) * p₀ ^ 2) + q ^ 2 * Δ_val / 2 ≤
        -(C / 768) * (n : ℝ) * Real.log (n : ℝ) := by
      have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith only [hlog_ge2]
      have hqΔ : q * Δ_val / 2 ≤ (1 / 2) * ((#B_R : ℝ) * p₀ ^ 2) := by
        calc
          q * Δ_val / 2 ≤ q * ((#B_R : ℝ) * (4 * (n : ℝ)) * p₀ ^ 3) / 2 := by gcongr
          _ = ((#B_R : ℝ) * p₀ ^ 2) * ((4 * (n : ℝ) * p₀) / (48 * Real.log (n : ℝ))) := by
                dsimp only [q]
                ring
          _ ≤ ((#B_R : ℝ) * p₀ ^ 2) * ((4 * (n : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ))) /
                (48 * Real.log (n : ℝ))) := by gcongr
          _ = (1 / 2) * ((#B_R : ℝ) * p₀ ^ 2) := by
                have h6 : 4 * (n : ℝ) * (6 * Real.log (n : ℝ) / (n : ℝ)) =
                    24 * Real.log (n : ℝ) := by
                  rw [mul_div_assoc', div_eq_iff hn_pos.ne']; ring
                have h48 : (24 * Real.log (n : ℝ)) / (48 * Real.log (n : ℝ)) = 1 / 2 := by
                  rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
                rw [h6, h48]; ring
      have hq_half_μ : (C / 768) * (n : ℝ) * Real.log (n : ℝ) ≤
          q * ((1 / 2) * ((#B_R : ℝ) * p₀ ^ 2)) := by
        calc
          (C / 768) * (n : ℝ) * Real.log (n : ℝ)
              = q * ((1 / 2) * ((C / 16) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
                dsimp only [q]
                rw [one_div_mul_eq_div, eq_div_iff (by positivity)]; ring
          _ ≤ q * ((1 / 2) * ((#B_R : ℝ) * p₀ ^ 2)) := by gcongr
      have hquad : q ^ 2 * Δ_val / 2 ≤ q * ((1 / 2) * ((#B_R : ℝ) * p₀ ^ 2)) := by
        calc
          q ^ 2 * Δ_val / 2 = q * (q * Δ_val / 2) := by ring
          _ ≤ q * ((1 / 2) * ((#B_R : ℝ) * p₀ ^ 2)) := mul_le_mul_of_nonneg_left hqΔ hq0
      linarith only [hq_half_μ, hquad]
    have hfactor2 :
        (ProbabilityTheory.uniformOn
          ((U.powersetCard (m - edgeCount R) : Finset (Finset (Sym2 W))) :
            Set (Finset (Sym2 W)))).real
          {E' : Finset (Sym2 W) | ∀ p ∈ B_R, ¬ pairEdges p ⊆ E'} ≤
        2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ)) :=
      hjanson.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
    exact (subgraphUniform_contain_and_no_booster_le hR_good.1 hm_le_G hrm hB_boost).trans
      (mul_le_mul hfactor1 hfactor2 measureReal_nonneg (by positivity))
  · push Not at hrm
    have hzero :
        (subgraphUniform G m).real
          {H : SimpleGraph W | R ≤ H ∧
            ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} = 0 := by
      obtain ⟨Q, hQ⟩ : ∃ Q : SimpleGraph W → Prop,
          Q = fun H ↦ R ≤ H ∧ ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H →
            ¬ IsBoosterPair G R e₁ e₂ := ⟨_, rfl⟩
      have hset_eq : {H : SimpleGraph W | R ≤ H ∧
          ∀ e₁ e₂ : Sym2 W, e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} =
          {H : SimpleGraph W | Q H} := by rw [hQ]
      classical
      rw [hset_eq, subgraphUniform_real_eq_card_div G Q, div_eq_zero_iff]
      left
      norm_cast
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H hH
      obtain ⟨_, _, hHm, hQH⟩ := Finset.mem_filter.mp hH
      rw [hQ] at hQH
      have := edgeCount_mono hQH.1
      omega
    rw [hzero]
    positivity

end SingleExpanderBound

/-! ### 3. Union Bound Over Good Expanders and Main Theorem (Lemma 3.17) -/

section MainTheorem

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinBooster {n : ℕ} (G : SimpleGraph (V n)) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Union bound over all good `(n/10, 2)`-expanders `R ≤ G_n` for a fixed edge count
`m ∈ [m⁻, m⁺]`. -/
private lemma union_bound_subgraphUniform_bad {n : ℕ} {G : SimpleGraph (V n)}
    {A B : Finset (V n)} {ε ξ C : ℝ}
    (hε0 : 0 < ε) (hC0 : 0 < C) (hn16 : 16 ≤ n) (hξ0 : 0 < ξ) (hξ40 : 5 * ξ ≤ 1 / 8)
    (hlog_xi : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 12) * (n : ℝ) ^ 2)
    (hxi_small : 5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) ≤ C / 1536)
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε)
    {m : ℕ}
    (hm_lo : Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)) ≤ m)
    (hm_hi : m ≤ Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ)))
    (hm_le_G : m ≤ edgeCount G)
    (hboost_all : ∀ R : SimpleGraph (V n),
      IsGoodExpander G R A B (1 / 10) ξ n →
      ∃ B_R : Finset (Sym2 (Sym2 (V n))),
        (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 (V n), p = s(e₁, e₂) ∧ IsBoosterPair G R e₁ e₂) ∧
        C * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧ ∀ e ∈ edgeFin G, #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n) :
    (subgraphUniform G m).real
        {H : SimpleGraph (V n) |
          ∃ R : SimpleGraph (V n),
            R ≤ H ∧ IsGoodExpander G R A B (1 / 10) ξ n ∧
            ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by
  classical
  have : Countable (V n) := inferInstance
  have _ := isProbabilityMeasure_subgraphUniform hm_le_G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨_, _, hec_ub⟩ := balanced_bipartite_deg_le_and_edges hbal hdirac
  let goodExp : Finset (SimpleGraph (V n)) :=
    (Finset.univ : Finset (SimpleGraph (V n))).filter fun R ↦
      IsGoodExpander G R A B (1 / 10) ξ n
  let rMax : ℕ := Nat.floor (5 * ξ * (n : ℝ) * Real.log (n : ℝ))
  have hunion_eq :
      {H : SimpleGraph (V n) |
        ∃ R : SimpleGraph (V n),
          R ≤ H ∧ IsGoodExpander G R A B (1 / 10) ξ n ∧
          ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} =
      ⋃ R ∈ goodExp,
        {H : SimpleGraph (V n) | R ≤ H ∧
          ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} := by
    ext H
    simp [goodExp]
  have hR_prob : ∀ R ∈ goodExp,
      (subgraphUniform G m).real
        {H : SimpleGraph (V n) | R ≤ H ∧
          ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} ≤
      (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
        (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by
    intro R hR
    have hR_good := (Finset.mem_filter.mp hR).2
    obtain ⟨B_R, hB1, hB2, hB3⟩ := hboost_all R hR_good
    exact single_expander_janson_bound hε0 hC0 hn16 hξ0 hξ40 hlog_xi hbal hdirac hR_good
      hm_lo hm_hi hm_le_G hB1 hB2 hB3
  have hfib_sum :
      ∑ R ∈ goodExp,
        (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
          (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) =
      ∑ r ∈ Finset.Iic rMax,
        ∑ R ∈ goodExp.filter (fun R ↦ edgeCount R = r),
          (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by
    refine (Finset.sum_fiberwise_of_maps_to (s := goodExp) (t := Finset.Iic rMax)
      (g := edgeCount) ?_ _).symm
    intro R hR
    have hR_good := (Finset.mem_filter.mp hR).2
    exact Finset.mem_Iic.mpr (Nat.le_floor hR_good.2.2.2.2.2)
  have hfiber_le : ∀ r ∈ Finset.Iic rMax,
      (∑ R ∈ goodExp.filter (fun R ↦ edgeCount R = r),
        (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
          (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ)))) ≤
      2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)) := by
    intro r hr
    have hr_le : r ≤ rMax := Finset.mem_Iic.mp hr
    have hconst : ∀ R ∈ goodExp.filter (fun R ↦ edgeCount R = r),
        (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
          (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) =
        (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
          (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := fun R hR ↦ by
      rw [(Finset.mem_filter.mp hR).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hfib_card : #(goodExp.filter fun R ↦ edgeCount R = r) ≤ (edgeCount G).choose r := by
      have hcard_G : edgeCount G = #(edgeFin G) := rfl
      rw [hcard_G, ← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (f := edgeFin) ?_ ?_
      · intro R hR
        obtain ⟨hRg, hRr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hR)
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨edgeFin_mono (Finset.mem_filter.mp hRg).2.1, hRr⟩
      · intro R₁ _ R₂ _ h
        ext u v
        have h1 : s(u, v) ∈ edgeFin R₁ ↔ s(u, v) ∈ edgeFin R₂ := by rw [h]
        simpa [mem_edgeFin_iff, mem_edgeSet] using h1
    have hfib_real :
        (#(goodExp.filter fun R ↦ edgeCount R = r) : ℝ) ≤ ((edgeCount G).choose r : ℝ) :=
      Nat.cast_le.mpr hfib_card
    have hprod_le :
        ((edgeCount G).choose r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r ≤
        Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Real.one_le_exp_iff]
        have harg_ge1 : 1 ≤ 3 * Real.exp 1 / (5 * ξ) := by
          rw [le_div_iff₀ (by positivity), one_mul]
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          linarith
        have hlog_arg : 0 ≤ Real.log (3 * Real.exp 1 / (5 * ξ)) := Real.log_nonneg harg_ge1
        positivity
      · exact choose_mul_prob_pow_le hn16 (Nat.one_le_iff_ne_zero.mpr hr0) hr_le
          hξ0 (by linarith) hec_ub
    have hexp_comb :
        Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) *
          (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) ≤
        2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)) := by
      have harg :
          5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ) +
            (-(C / 768) * (n : ℝ) * Real.log (n : ℝ)) ≤
          -(C / 1536) * (n : ℝ) * Real.log (n : ℝ) := by
        have h1 : 5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * ((n : ℝ) * Real.log (n : ℝ)) ≤
            (C / 1536) * ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hxi_small (by positivity)
        linarith
      calc
        Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ)))
            = 2 * (Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) *
                (n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by ring
        _ = 2 * Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) *
              (n : ℝ) * Real.log (n : ℝ) +
              (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by rw [← Real.exp_add]
        _ ≤ 2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)) := by gcongr
    calc
      (#(goodExp.filter fun R ↦ edgeCount R = r) : ℝ) *
          ((3 * Real.log (n : ℝ) / (n : ℝ)) ^ r *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))))
          = ((#(goodExp.filter fun R ↦ edgeCount R = r) : ℝ) *
              (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r) *
              (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by ring
      _ ≤ (((edgeCount G).choose r : ℝ) * (3 * Real.log (n : ℝ) / (n : ℝ)) ^ r) *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by gcongr
      _ ≤ Real.exp (5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) * (n : ℝ) * Real.log (n : ℝ)) *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := by gcongr
      _ ≤ 2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)) := hexp_comb
  have hIic_card : (#(Finset.Iic rMax) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.card_Iic, Nat.cast_add, Nat.cast_one]
    have hrMax_le : (rMax : ℝ) ≤ (1 / 12) * (n : ℝ) ^ 2 :=
      (Nat.floor_le (by positivity)).trans hlog_xi
    have hn_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith
  calc
    (subgraphUniform G m).real
        {H : SimpleGraph (V n) |
          ∃ R : SimpleGraph (V n),
            R ≤ H ∧ IsGoodExpander G R A B (1 / 10) ξ n ∧
            ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂}
        = (subgraphUniform G m).real
            (⋃ R ∈ goodExp,
              {H : SimpleGraph (V n) | R ≤ H ∧
                ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H →
                  ¬ IsBoosterPair G R e₁ e₂}) := by
          rw [hunion_eq]
    _ ≤ ∑ R ∈ goodExp,
          (subgraphUniform G m).real
            {H : SimpleGraph (V n) | R ≤ H ∧
              ∀ e₁ e₂ : Sym2 (V n), e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair G R e₁ e₂} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ R ∈ goodExp,
          (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
            (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) :=
          Finset.sum_le_sum hR_prob
    _ = ∑ r ∈ Finset.Iic rMax,
          ∑ R ∈ goodExp.filter (fun R ↦ edgeCount R = r),
            (3 * Real.log (n : ℝ) / (n : ℝ)) ^ edgeCount R *
              (2 * Real.exp (-(C / 768) * (n : ℝ) * Real.log (n : ℝ))) := hfib_sum
    _ ≤ ∑ _r ∈ Finset.Iic rMax, 2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)) :=
          Finset.sum_le_sum hfiber_le
    _ = (#(Finset.Iic rMax) : ℝ) * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by gcongr

/-- **Lemma 3.17**:
For every `ε > 0` (generalizing `ε ∈ (0, 1/2]`), there exists `ξ₀ > 0` such that for all
`ξ ∈ (0, ξ₀)`, with high probability every good `(n/10, 2)`-expander `R ≤ G_{τ_2}` with
`e(R) ≤ 5 ξ n log n` admits a booster pair `{e₁, e₂} ⊆ E(G_{τ_2}) \ E(R)`. -/
theorem existence_booster_pair (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
          ∀ R : SimpleGraph (V n),
            R ≤ processGraph (G n) σ (tauTwo (G n) σ) →
            IsGoodExpander (G n) R (A n) (B n) (1 / 10) ξ n →
            ∃ e₁ e₂ : Sym2 (V n),
              e₁ ∈ edgeFin (processGraph (G n) σ (tauTwo (G n) σ)) ∧
              e₂ ∈ edgeFin (processGraph (G n) σ (tauTwo (G n) σ)) ∧
              IsBoosterPair (G n) R e₁ e₂}) := by
  obtain ⟨c, hc0, hmany⟩ := many_boosters
  obtain ⟨N₀, hboost_many⟩ := hmany hε0 (by norm_num : (0 : ℝ) < 1)
  let C : ℝ := c * ε
  have hC0 : 0 < C := mul_pos hc0 hε0
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_40, hξ_bound⟩ := exists_xi_bound (by positivity : 0 < C / 1536)
  refine ⟨ξ₀, hξ₀_pos, fun ξ hξ ↦ ?_⟩
  rcases hξ with ⟨hξ_pos, hξ_lt⟩
  have hξ40 : 5 * ξ ≤ 1 / 8 := by linarith
  have hxi_small : 5 * ξ * Real.log (3 * Real.exp 1 / (5 * ξ)) ≤ C / 1536 :=
    hξ_bound ξ ⟨hξ_pos, hξ_lt⟩
  let mMinus : ℕ → ℕ := fun n ↦
    Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let mPlus : ℕ → ℕ := fun n ↦
    Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let goodEvent : ∀ n, Set (Equiv.Perm (edgeFin (G n))) := fun n ↦
    {σ : Equiv.Perm (edgeFin (G n)) |
      ∀ R : SimpleGraph (V n),
        R ≤ processGraph (G n) σ (tauTwo (G n) σ) →
        IsGoodExpander (G n) R (A n) (B n) (1 / 10) ξ n →
        ∃ e₁ e₂ : Sym2 (V n),
          e₁ ∈ edgeFin (processGraph (G n) σ (tauTwo (G n) σ)) ∧
          e₂ ∈ edgeFin (processGraph (G n) σ (tauTwo (G n) σ)) ∧
          IsBoosterPair (G n) R e₁ e₂}
  have hwin := hitting_time_window_nat G A B hε0 hbal hdirac
  have hwin_bad : Tendsto (fun n ↦
      (edgeOrderMeasure (G n)).real
        ({σ : Equiv.Perm (edgeFin (G n)) |
          mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n}ᶜ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦
        1 - (edgeOrderMeasure (G n)).real
          {σ : Equiv.Perm (edgeFin (G n)) |
            mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n})
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hwin
    rw [sub_self] at h1
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    exact (probReal_compl_eq_one_sub (Set.toFinite _).measurableSet).symm
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_zero
  have hlog_ev1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (60 * ξ) :=
    (hlog_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (60 * ξ)))).mono
      fun _ h ↦ h.le
  have hlog_ev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 :=
    (hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun _ h ↦ h.le
  have hbad_zero : Tendsto (fun n ↦ (edgeOrderMeasure (G n)).real (goodEvent n)ᶜ)
      atTop (nhds 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        (edgeOrderMeasure (G n)).real
          ({σ : Equiv.Perm (edgeFin (G n)) |
            mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n}ᶜ) +
        2 * ((n : ℝ) ^ 4 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))))
        atTop (nhds (0 + 2 * 0)) :=
      hwin_bad.add
        ((tendsto_pow_four_mul_exp_neg_mul_log (by positivity : 0 < C / 1536)).const_mul 2)
    rw [mul_zero, add_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hbal, hdirac, hlog_ev1, hlog_ev2,
      eventually_ge_atTop (max (max N₀ 16) (Nat.ceil (1 / ε) + 1))] with
      n hbn hdn hlog1 hlog2 hn_big
    have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_big)
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_big)
    have heps_ceil : Nat.ceil (1 / ε) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn_big)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    obtain ⟨_, hec_lb, hec_ub⟩ := balanced_bipartite_deg_le_and_edges hbn hdn
    have hec_half : (1 / 2) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hlog_xi : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 12) * (n : ℝ) ^ 2 := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) / (60 * ξ) :=
        ((div_le_iff₀ hn_pos).mp hlog1).trans_eq (by ring)
      have h2 : (60 * ξ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 60 * ξ by positivity)
        have hcancel : 60 * ξ * ((n : ℝ) / (60 * ξ)) = (n : ℝ) :=
          mul_div_cancel₀ _ (by positivity)
        linarith
      calc
        5 * ξ * (n : ℝ) * Real.log (n : ℝ)
            = (1 / 12) * (n : ℝ) * ((60 * ξ) * Real.log (n : ℝ)) := by ring
        _ ≤ (1 / 12) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (1 / 12) * (n : ℝ) ^ 2 := by ring
    have hmPlus_le_half : (mPlus n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ 2 + 1 := by
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by positivity)
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
        linarith [(div_le_iff₀ hn_pos).mp hlog2]
      have h2 : (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) ≤
          (1 / 2) * (n : ℝ) ^ 2 := by
        calc
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)
              ≤ (2 * ((n : ℝ) / 4) / (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
          _ = (1 / 2) * (n : ℝ) ^ 2 := by
            rw [div_mul_eq_mul_div, div_eq_iff hn_pos.ne']; ring
      linarith
    have hmPlus_le_G : mPlus n ≤ edgeCount (G n) := by
      have h1_le_eps : (1 : ℝ) ≤ ε * (n : ℝ) := by
        have h1 : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast heps_ceil)
        linarith [(div_le_iff₀ hε0).mp h1]
      have h1_le_eps_sq : (1 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
        have hn_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        nlinarith
      have : (mPlus n : ℝ) ≤ (edgeCount (G n) : ℝ) := by linarith
      exact Nat.cast_le.mp this
    have hboost_all : ∀ R : SimpleGraph (V n),
        IsGoodExpander (G n) R (A n) (B n) (1 / 10) ξ n →
        ∃ B_R : Finset (Sym2 (Sym2 (V n))),
          (∀ p ∈ B_R, ∃ e₁ e₂ : Sym2 (V n), p = s(e₁, e₂) ∧ IsBoosterPair (G n) R e₁ e₂) ∧
          C * (n : ℝ) ^ 3 ≤ (#B_R : ℝ) ∧
          ∀ e ∈ edgeFin (G n), #(B_R.filter fun p ↦ e ∈ p) ≤ 2 * n := by
      intro R hR
      have hR1 : IsGoodExpander (G n) R (A n) (B n) (1 / 10) 1 n := by
        refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, ?_⟩
        have h1 : 5 * ξ * (n : ℝ) * Real.log (n : ℝ) ≤ 5 * 1 * (n : ℝ) * Real.log (n : ℝ) := by
          have : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith
        exact hR.2.2.2.2.2.trans h1
      exact hboost_many hN₀_le hbn hdn hR1
    let winSet : Set (Equiv.Perm (edgeFin (G n))) :=
      {σ | mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n}
    let badM : ℕ → Set (Equiv.Perm (edgeFin (G n))) := fun m ↦
      {σ | ∃ R : SimpleGraph (V n),
        R ≤ processGraph (G n) σ m ∧ IsGoodExpander (G n) R (A n) (B n) (1 / 10) ξ n ∧
        ∀ e₁ e₂ : Sym2 (V n),
          e₁ ∈ edgeFin (processGraph (G n) σ m) →
          e₂ ∈ edgeFin (processGraph (G n) σ m) →
          ¬ IsBoosterPair (G n) R e₁ e₂}
    have hsub_union :
        (goodEvent n)ᶜ ⊆ winSetᶜ ∪ ⋃ m ∈ Finset.Icc (mMinus n) (mPlus n), badM m := by
      intro σ hσ
      by_cases hwin_σ : σ ∈ winSet
      · right
        simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
          not_and] at hσ
        obtain ⟨R, hR_sub, hR_good, hno⟩ := hσ
        refine Set.mem_biUnion (Finset.mem_Icc.mpr hwin_σ) ?_
        exact ⟨R, hR_sub, hR_good, hno⟩
      · exact Or.inl hwin_σ
    have hm_bound : ∀ m ∈ Finset.Icc (mMinus n) (mPlus n),
        (edgeOrderMeasure (G n)).real (badM m) ≤
          (n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by
      intro m hm_mem
      rcases Finset.mem_Icc.mp hm_mem with ⟨hm_lo, hm_hi⟩
      have hm_le_G : m ≤ edgeCount (G n) := hm_hi.trans hmPlus_le_G
      have hmap := map_edgeOrderMeasure_processGraph (G n) hm_le_G
      have hmeas : (edgeOrderMeasure (G n)).real (badM m) =
          (subgraphUniform (G n) m).real
            {H : SimpleGraph (V n) |
              ∃ R : SimpleGraph (V n),
                R ≤ H ∧ IsGoodExpander (G n) R (A n) (B n) (1 / 10) ξ n ∧
                ∀ e₁ e₂ : Sym2 (V n),
                  e₁ ∈ edgeFin H → e₂ ∈ edgeFin H → ¬ IsBoosterPair (G n) R e₁ e₂} := by
        symm
        rw [← hmap, measureReal_def,
          Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
          ← measureReal_def]
        rfl
      rw [hmeas]
      exact union_bound_subgraphUniform_bad hε0 hC0 hn16 hξ_pos hξ40 hlog_xi hxi_small
        hbn hdn hm_lo hm_hi hm_le_G hboost_all
    have hIcc_card : (#(Finset.Icc (mMinus n) (mPlus n)) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : #(Finset.Icc (mMinus n) (mPlus n)) ≤ mPlus n + 1 := by
        rw [Nat.card_Icc]
        omega
      have h1 : (#(Finset.Icc (mMinus n) (mPlus n)) : ℝ) ≤ (mPlus n : ℝ) + 1 := by
        exact_mod_cast hle
      have hn_ge : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      nlinarith
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    calc
      (edgeOrderMeasure (G n)).real (goodEvent n)ᶜ
          ≤ (edgeOrderMeasure (G n)).real
              (winSetᶜ ∪ ⋃ m ∈ Finset.Icc (mMinus n) (mPlus n), badM m) :=
            measureReal_mono hsub_union (measure_ne_top _ _)
      _ ≤ (edgeOrderMeasure (G n)).real winSetᶜ +
            (edgeOrderMeasure (G n)).real (⋃ m ∈ Finset.Icc (mMinus n) (mPlus n), badM m) :=
            measureReal_union_le _ _
      _ ≤ (edgeOrderMeasure (G n)).real winSetᶜ +
            ∑ m ∈ Finset.Icc (mMinus n) (mPlus n), (edgeOrderMeasure (G n)).real (badM m) := by
            gcongr
            exact measureReal_biUnion_finset_le _ _
      _ ≤ (edgeOrderMeasure (G n)).real winSetᶜ +
            ∑ _m ∈ Finset.Icc (mMinus n) (mPlus n),
              (n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by
            gcongr
            exact hm_bound _ ‹_›
      _ = (edgeOrderMeasure (G n)).real winSetᶜ +
            (#(Finset.Icc (mMinus n) (mPlus n)) : ℝ) *
              ((n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (edgeOrderMeasure (G n)).real winSetᶜ +
            (n : ℝ) ^ 2 *
              ((n : ℝ) ^ 2 * (2 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ)))) := by
            gcongr
      _ = (edgeOrderMeasure (G n)).real winSetᶜ +
            2 * ((n : ℝ) ^ 4 * Real.exp (-(C / 1536) * (n : ℝ) * Real.log (n : ℝ))) := by ring
  have hcompl_one : Tendsto (fun n ↦ 1 - (edgeOrderMeasure (G n)).real (goodEvent n)ᶜ)
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hbad_zero
  rw [sub_zero] at hcompl_one
  refine hcompl_one.congr' (Eventually.of_forall fun n ↦ ?_)
  have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
  have hadd := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n))
    (s := goodEvent n) (Set.toFinite _).measurableSet
  rw [probReal_univ] at hadd
  linarith

end MainTheorem

end Papers.arxiv_2606_11992
