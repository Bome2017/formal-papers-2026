module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import Papers.arxiv_2602_19744.ComposedMeasures

import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Countable.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Countable-Branch Examples: Gauss, Rényi, and $a$-Adic Compositions (Examples 4–5)

Formalization of Examples 4 and 5 in Section 4 of Fritz Schweiger, *Invariant measures for
piecewise fractional linear maps* (`arXiv:2602.19744`), deriving explicit infinite-series
invariant densities for $Z = S \circ T$ from the known invariant densities of $U = T \circ S$
for the Gauss map (`GenContFract.gaussMap`) and the Rényi (backward continued fraction) map
composed with $x \mapsto a x \pmod 1$ ($a \ge 2$).

## Main declarations

- `Papers.«arxiv-2602.19744».gaussMap`, `Papers.«arxiv-2602.19744».gaussMap_eq_ite`,
  `Papers.«arxiv-2602.19744».renyiMap`, `Papers.«arxiv-2602.19744».aAdicMap`: the
  countable-branch Gauss map $1/x - \lfloor 1/x \rfloor$ (reusing `GenContFract.gaussMap`),
  Rényi map $x/(1 - x) - \lfloor x/(1 - x) \rfloor$, and $a$-adic map
  $a x - \lfloor a x \rfloor$.
- `Papers.«arxiv-2602.19744».example_4_pointwise`,
  `Papers.«arxiv-2602.19744».example_4_inverse_branches`,
  `Papers.«arxiv-2602.19744».example_4_kuzmin_U`,
  `Papers.«arxiv-2602.19744».example_4_density_Z`,
  `Papers.«arxiv-2602.19744».example_4_kuzmin_Z`,
  `Papers.«arxiv-2602.19744».example_4_measurePreserving`: Example 4 ($U = T \circ S$ with density
  $h(x) = 1/(a + x)$ and $Z = S \circ T$ with density
  $g(x) = \sum_{m=1}^\infty \frac{1}{(a m + 1 + a x)(m + x)}$, plus `Measure.map` and
  `MeasurePreserving` theorems).
- `Papers.«arxiv-2602.19744».example_5_pointwise`,
  `Papers.«arxiv-2602.19744».example_5_inverse_branches_Z`,
  `Papers.«arxiv-2602.19744».example_5_kuzmin_U`,
  `Papers.«arxiv-2602.19744».example_5_density_Z`,
  `Papers.«arxiv-2602.19744».example_5_kuzmin_Z`,
  `Papers.«arxiv-2602.19744».example_5_measurePreserving`: Example 5 ($U = T \circ S$ with density
  $h(x) = 1/(a - 1 + x)$ and $Z = S \circ T$ with density
  $g(x) = \sum_{m=0}^\infty \frac{1}{(a m + a - 1 + a x)(m + 1 + x)}$, plus `Measure.map` and
  `MeasurePreserving` theorems).

## Source correspondence

- `InvariantMeasures.tex` (Section 4, lines 185–195):
  Example 4 (lines 185–191) and Example 5 (lines 192–195).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19744

open Filter Function MeasureTheory Set
open scoped Topology ENNReal Matrix

section Maps

/-- Gauss continued-fraction map $S(x) = 1/x - \lfloor 1/x \rfloor$ for $x > 0$ (and $0$ at $0$),
reusing `GenContFract.gaussMap`. -/
noncomputable abbrev gaussMap : ℝ → ℝ :=
  GenContFract.gaussMap

/-- Pointwise piecewise formula for `gaussMap`. -/
lemma gaussMap_eq_ite (x : ℝ) :
    gaussMap x = if x = 0 then 0 else 1 / x - (⌊1 / x⌋ : ℝ) := by
  split_ifs with hx
  · rw [hx]
    exact GenContFract.gaussMap_zero
  · change GenContFract.gaussMap x = 1 / x - (⌊1 / x⌋ : ℝ)
    rw [GenContFract.gaussMap_eq_fract_inv x, Int.fract, one_div]

/-- Rényi (backward continued-fraction) map $S(x) = \frac{x}{1 - x} - \lfloor \frac{x}{1 - x}
\rfloor$ for $x \neq 1$ (and $0$ at $1$). -/
@[expose] noncomputable def renyiMap (x : ℝ) : ℝ :=
  if x = 1 then 0 else x / (1 - x) - (⌊x / (1 - x)⌋ : ℝ)

/-- $a$-adic piecewise linear map $T_a(x) = a x - \lfloor a x \rfloor$. -/
@[expose] noncomputable def aAdicMap (a : ℕ) (x : ℝ) : ℝ :=
  (a : ℝ) * x - (⌊(a : ℝ) * x⌋ : ℝ)

/-- Measurability of `gaussMap`. -/
lemma measurable_gaussMap : Measurable gaussMap :=
  GenContFract.measurable_gaussMap

/-- Measurability of `renyiMap`. -/
lemma measurable_renyiMap : Measurable renyiMap := by
  have heq : renyiMap = fun x : ℝ ↦
      if x = 1 then 0 else x / (1 - x) - (⌊x / (1 - x)⌋ : ℝ) := rfl
  rw [heq]
  refine Measurable.ite measurableSet_eq measurable_const ?_
  have hq : Measurable fun x : ℝ ↦ x / (1 - x) :=
    measurable_id.div (measurable_const.sub measurable_id)
  exact hq.sub ((Measurable.of_discrete : Measurable ((↑) : ℤ → ℝ)).comp hq.floor)

/-- Measurability of `aAdicMap a`. -/
lemma measurable_aAdicMap (a : ℕ) : Measurable (aAdicMap a) := by
  have heq : aAdicMap a = fun x : ℝ ↦ (a : ℝ) * x - (⌊(a : ℝ) * x⌋ : ℝ) := rfl
  rw [heq]
  have hmul : Measurable fun x : ℝ ↦ (a : ℝ) * x := measurable_const.mul measurable_id
  exact hmul.sub ((Measurable.of_discrete : Measurable ((↑) : ℤ → ℝ)).comp hmul.floor)

end Maps

section TelescopingAndMeasureHelpers

private lemma hasSum_recip_arith_prog {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ 1 / (c + (n : ℝ) * s) - 1 / (c + ((n + 1 : ℕ) : ℝ) * s)) (1 / c) := by
  have ht : Tendsto (fun n : ℕ ↦ 1 / (c + (n : ℝ) * s)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_left atTop c
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / (c + (n : ℝ) * s) - 1 / (c + ((n + 1 : ℕ) : ℝ) * s)) =
        1 / (c + (0 : ℕ) * s) - 1 / (c + (N : ℝ) * s) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub ht
  · intro n
    have ha : 0 < c + (n : ℝ) * s := by positivity
    push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha (by linarith))

/-- Telescoping series $\sum_{n=0}^\infty \left(\frac{1}{c + n \cdot s} -
\frac{1}{c + (n + 1) \cdot s}\right) = \frac{1}{c}$ for $c > 0$ and $s > 0$. -/
lemma tsum_recip_arith_prog {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∑' n : ℕ, (1 / (c + (n : ℝ) * s) - 1 / (c + ((n + 1 : ℕ) : ℝ) * s)) = 1 / c :=
  (hasSum_recip_arith_prog hc hs).tsum_eq

/-- Summability of $\sum_{m=0}^\infty \frac{1}{(p_1 m + q_1)(p_2 m + q_2)}$ when $p_1, p_2 > 0$
and $q_1, q_2 > 0$. -/
lemma summable_inv_linear_prod {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁ : 0 < p₁) (hq₁ : 0 < q₁) (hp₂ : 0 < p₂) (hq₂ : 0 < q₂) :
    Summable fun m : ℕ ↦ 1 / ((p₁ * (m : ℝ) + q₁) * (p₂ * (m : ℝ) + q₂)) := by
  have hsq : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 : ℝ) :=
    (Real.summable_nat_rpow_inv.mpr one_lt_two).congr fun n ↦ by simp [one_div]
  have h0 : Summable fun m : ℕ ↦ if m = 0 then 1 / (q₁ * q₂) else 0 :=
    (hasSum_single 0 fun _ h ↦ by simp [h]).summable
  have hcomp : Summable fun m : ℕ ↦
      (1 / (p₁ * p₂)) * (1 / (m : ℝ) ^ (2 : ℝ)) + (if m = 0 then 1 / (q₁ * q₂) else 0) :=
    (hsq.mul_left (1 / (p₁ * p₂))).add h0
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hcomp
  · positivity
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp only [hm0, ↓reduceIte, add_zero]
      have h1 : p₁ * (m : ℝ) ≤ p₁ * (m : ℝ) + q₁ := by linarith
      have h2 : p₂ * (m : ℝ) ≤ p₂ * (m : ℝ) + q₂ := by linarith
      have hprod : p₁ * p₂ * (m : ℝ) ^ 2 ≤ (p₁ * (m : ℝ) + q₁) * (p₂ * (m : ℝ) + q₂) := by
        calc p₁ * p₂ * (m : ℝ) ^ 2 = (p₁ * (m : ℝ)) * (p₂ * (m : ℝ)) := by ring
          _ ≤ (p₁ * (m : ℝ) + q₁) * (p₂ * (m : ℝ) + q₂) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      calc 1 / ((p₁ * (m : ℝ) + q₁) * (p₂ * (m : ℝ) + q₂))
          ≤ 1 / (p₁ * p₂ * (m : ℝ) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hprod
        _ = (1 / (p₁ * p₂)) * (1 / (m : ℝ) ^ (2 : ℝ)) := by norm_cast; ring

private lemma measure_withDensity_Icc_pos_and_finite {f : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hbound : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ f x ∧ f x ≤ C) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f x))
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ := by
  intro μ
  have hμ_eq : μ (Icc 0 1) = ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (f x) := by
    simp only [μ, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_self]
  rw [hμ_eq]
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  constructor
  · calc (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
      _ = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal c := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (f x) :=
          setLIntegral_mono' measurableSet_Icc
            fun x hx ↦ ENNReal.ofReal_le_ofReal (hbound x hx).1
  · calc ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (f x)
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal C :=
          setLIntegral_mono' measurableSet_Icc
            fun x hx ↦ ENNReal.ofReal_le_ofReal (hbound x hx).2
      _ = ENNReal.ofReal C := by
          rw [setLIntegral_const, hvol, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top

private lemma iUnion_Ioo_antitone_props (f : ℕ → ℝ) (hf0 : f 0 = 1) (hf_anti : Antitone f)
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, f n ≤ y) :
    let I : ℕ → Set ℝ := fun k ↦ Ioo (f (k + 1)) (f k)
    (∀ k, MeasurableSet (I k)) ∧
    (∀ k, I k ⊆ Ioo (0 : ℝ) 1) ∧
    Pairwise (Disjoint on I) ∧
    (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, I k := by
  intro I
  have hIsub : ∀ k, I k ⊆ Ioo (0 : ℝ) 1 := fun k y hy ↦
    ⟨lt_of_le_of_lt (hf_nonneg (k + 1)) hy.1,
      lt_of_lt_of_le hy.2 (hf0 ▸ hf_anti (Nat.zero_le k))⟩
  refine ⟨fun _ ↦ measurableSet_Ioo, hIsub, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : f j ≤ f (i + 1) := hf_anti hlt
      linarith [hyi.1, hyj.2]
    · have hle : f i ≤ f (j + 1) := hf_anti hlt
      linarith [hyi.2, hyj.1]
  · classical
    have hN_zero : volume (({0, 1} : Set ℝ) ∪ Set.range f) = 0 :=
      (((Set.countable_singleton (1 : ℝ)).insert 0).union (Set.countable_range f)).measure_zero
        volume
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hN_zero
    by_contra hyN
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range, not_or,
      not_exists] at hyN
    apply hy
    constructor
    · intro hyIcc
      have hy01 : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hyN.1.1), lt_of_le_of_ne hyIcc.2 hyN.1.2⟩
      have hex : ∃ n : ℕ, f n ≤ y := hf_lim y hy01
      set n := Nat.find hex
      have hn_spec : f n ≤ y := Nat.find_spec hex
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, hf0] at hn_spec
        linarith [hy01.2]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hfk_lt : y < f k := by
        have hlt_n : k < n := by omega
        exact lt_of_not_ge (Nat.find_min hex hlt_n)
      have hfk1_lt : f (k + 1) < y := by
        rw [hk] at hn_spec
        exact lt_of_le_of_ne hn_spec (hyN.2 (k + 1))
      exact mem_iUnion.mpr ⟨k, hfk1_lt, hfk_lt⟩
    · intro hyU
      rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
      exact Ioo_subset_Icc_self (hIsub k hyk)

private lemma iUnion_Ioo_monotone_props (f : ℕ → ℝ) (hf0 : f 0 = 0) (hf_mono : Monotone f)
    (hf_le_one : ∀ k, f k ≤ 1) (hf_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, y ≤ f n) :
    let I : ℕ → Set ℝ := fun k ↦ Ioo (f k) (f (k + 1))
    (∀ k, MeasurableSet (I k)) ∧
    (∀ k, I k ⊆ Ioo (0 : ℝ) 1) ∧
    Pairwise (Disjoint on I) ∧
    (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, I k := by
  intro I
  have hIsub : ∀ k, I k ⊆ Ioo (0 : ℝ) 1 := fun k y hy ↦
    ⟨lt_of_le_of_lt (hf0 ▸ hf_mono (Nat.zero_le k)) hy.1,
      lt_of_lt_of_le hy.2 (hf_le_one (k + 1))⟩
  refine ⟨fun _ ↦ measurableSet_Ioo, hIsub, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : f (i + 1) ≤ f j := hf_mono hlt
      linarith [hyi.2, hyj.1]
    · have hle : f (j + 1) ≤ f i := hf_mono hlt
      linarith [hyi.1, hyj.2]
  · classical
    have hN_zero : volume (({0, 1} : Set ℝ) ∪ Set.range f) = 0 :=
      (((Set.countable_singleton (1 : ℝ)).insert 0).union (Set.countable_range f)).measure_zero
        volume
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hN_zero
    by_contra hyN
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range, not_or,
      not_exists] at hyN
    apply hy
    constructor
    · intro hyIcc
      have hy01 : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hyN.1.1), lt_of_le_of_ne hyIcc.2 hyN.1.2⟩
      have hex : ∃ n : ℕ, y ≤ f n := hf_lim y hy01
      set n := Nat.find hex
      have hn_spec : y ≤ f n := Nat.find_spec hex
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, hf0] at hn_spec
        linarith [hy01.1]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hfk_lt : f k < y := by
        have hlt_n : k < n := by omega
        exact lt_of_not_ge (Nat.find_min hex hlt_n)
      have hfk1_lt : y < f (k + 1) := by
        rw [hk] at hn_spec
        exact lt_of_le_of_ne hn_spec (Ne.symm (hyN.2 (k + 1)))
      exact mem_iUnion.mpr ⟨k, hfk_lt, hfk1_lt⟩
    · intro hyU
      rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
      exact Ioo_subset_Icc_self (hIsub k hyk)

end TelescopingAndMeasureHelpers

section Example4

/-- **Example 4 (pointwise formulas for $U = T \circ S$ and $Z = S \circ T$)**:
For $S(x) = 1/x - k$ ($k = \lfloor 1/x \rfloor$) and $T(x) = a x - j$ ($j = \lfloor a x \rfloor$),
we have $U(x) = T(S(x)) = \frac{a}{x} - (a k + j)$ and (when $a x - j \neq 0$)
$Z(x) = S(T(x)) = \frac{1 + k j - a k x}{-j + a x}$ where $k = \lfloor 1 / (a x - j) \rfloor$. -/
theorem example_4_pointwise (a : ℕ) {x : ℝ} (hx0 : x ≠ 0) :
    let k := ⌊1 / x⌋
    let j := ⌊(a : ℝ) * (1 / x - (k : ℝ))⌋
    aAdicMap a (gaussMap x) = (a : ℝ) / x - ((a : ℝ) * (k : ℝ) + (j : ℝ)) ∧
    (aAdicMap a x ≠ 0 →
      let j' := ⌊(a : ℝ) * x⌋
      let k' := ⌊1 / ((a : ℝ) * x - (j' : ℝ))⌋
      gaussMap (aAdicMap a x) =
        (1 + (k' : ℝ) * (j' : ℝ) - (a : ℝ) * (k' : ℝ) * x) / (-(j' : ℝ) + (a : ℝ) * x)) := by
  intro k j
  refine ⟨?_, ?_⟩
  · simp only [aAdicMap, gaussMap_eq_ite, hx0, ↓reduceIte, k, j]
    ring
  · intro hTx j' k'
    rw [gaussMap_eq_ite]
    dsimp only [aAdicMap, j', k'] at hTx ⊢
    simp only [hTx, ↓reduceIte]
    have hden' : -(⌊(a : ℝ) * x⌋ : ℝ) + (a : ℝ) * x ≠ 0 := by
      intro h0
      apply hTx
      linear_combination h0
    field_simp
    ring

/-- **Example 4 (right-inverse branches for $S$, $U = T \circ S$, and $Z = S \circ T$)**:
For $a \ge 2$ and $x \in (0, 1)$, the branches $\zeta_m(x) = 1/(m + 1 + x)$ ($m \in \mathbb{N}$),
$V_k(x) = a/(a + k + x)$ ($k \in \mathbb{N}$), and
$W_{k,j}(x) = (j(k + 1 + x) + 1)/(a(k + 1 + x))$ ($k \in \mathbb{N}$, $0 \le j < a$)
are right-inverse branches of $S = \mathrm{gaussMap}$, $U = T_a \circ S$, and $Z = S \circ T_a$,
respectively. -/
theorem example_4_inverse_branches {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ m : ℕ, gaussMap (1 / (((m + 1 : ℕ) : ℝ) + x)) = x) ∧
    (∀ k : ℕ, aAdicMap a (gaussMap ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x))) = x) ∧
    (∀ k : ℕ, ∀ j < a,
      gaussMap (aAdicMap a (((j : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1) /
        ((a : ℝ) * (((k + 1 : ℕ) : ℝ) + x)))) = x) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
  have hS : ∀ m : ℕ, gaussMap (1 / (((m + 1 : ℕ) : ℝ) + x)) = x := by
    intro m
    have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + x := by positivity
    have hy0 : 1 / (((m + 1 : ℕ) : ℝ) + x) ≠ 0 := one_div_ne_zero (ne_of_gt hden_pos)
    have hfl : ⌊((m + 1 : ℕ) : ℝ) + x⌋ = ((m + 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [gaussMap_eq_ite, hy0, ↓reduceIte, one_div_one_div, hfl]
    push_cast
    ring
  refine ⟨hS, fun k ↦ ?_, fun k j _hj ↦ ?_⟩
  · have hden_pos : (0 : ℝ) < (a : ℝ) + (k : ℝ) + x := by positivity
    have hy0 : (a : ℝ) / ((a : ℝ) + (k : ℝ) + x) ≠ 0 :=
      div_ne_zero ha_ne (ne_of_gt hden_pos)
    have hinv : 1 / ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) =
        ((a : ℝ) + (k : ℝ) + x) / (a : ℝ) := by
      rw [one_div_div]
    set q : ℕ := k / a
    set r : ℕ := k % a
    have hdiv_nat : k = a * q + r := (Nat.div_add_mod k a).symm
    have hr_lt : r < a := Nat.mod_lt k (by omega)
    have hdecomp : ((a : ℝ) + (k : ℝ) + x) / (a : ℝ) =
        ((q + 1 : ℕ) : ℝ) + ((r : ℝ) + x) / (a : ℝ) := by
      have hk_real : (k : ℝ) = (a : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_nat
      rw [hk_real]
      push_cast
      field_simp [ha_ne]
      ring
    have hfl1 : ⌊((a : ℝ) + (k : ℝ) + x) / (a : ℝ)⌋ = ((q + 1 : ℕ) : ℤ) := by
      rw [hdecomp, Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩
      · have : 0 ≤ ((r : ℝ) + x) / (a : ℝ) := by positivity
        linarith
      · have hlt1 : ((r : ℝ) + x) / (a : ℝ) < 1 := by
          rw [div_lt_one ha_pos]
          have hr_le : (r : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hr_lt
          linarith
        linarith
    have hgauss : gaussMap ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) = ((r : ℝ) + x) / (a : ℝ) := by
      simp only [gaussMap_eq_ite, hy0, ↓reduceIte, hinv, hfl1]
      rw [hdecomp]
      push_cast
      ring
    have hmul : (a : ℝ) * gaussMap ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) = (r : ℝ) + x := by
      rw [hgauss, mul_div_cancel₀ _ ha_ne]
    have hfl2 : ⌊(r : ℝ) + x⌋ = (r : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [aAdicMap, hmul, hfl2]
    push_cast
    ring
  · set m : ℝ := ((k + 1 : ℕ) : ℝ) + x
    have hm1 : 1 < m := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hm_pos : 0 < m := by linarith
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    have hmul : (a : ℝ) * (((j : ℝ) * m + 1) / ((a : ℝ) * m)) = (j : ℝ) + 1 / m := by
      field_simp [ha_ne, hm_ne]
    have hfl : ⌊(j : ℝ) + 1 / m⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩
      · have : 0 ≤ 1 / m := by positivity
        linarith
      · have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm1
        linarith
    have haAdic : aAdicMap a (((j : ℝ) * m + 1) / ((a : ℝ) * m)) = 1 / m := by
      simp only [aAdicMap, hmul, hfl]
      push_cast
      ring
    rw [haAdic]
    exact hS k

private lemma tendsto_sum_range {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (n : ℕ) (f : ℕ → ℕ → α) (g : ℕ → α)
    (hf : ∀ j < n, Tendsto (f j) atTop (𝓝 (g j))) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range n, f j N) atTop (𝓝 (∑ j ∈ Finset.range n, g j)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

/-- **Example 4 (Kuzmin equation for $U = T \circ S$ with density $h(x) = 1/(a + x)$)**:
For $a \ge 2$ and $x > 0$, summing over all inverse branches $V_n(x) = a/(n + x)$ ($n \ge a$)
of $U$ gives $\sum_{k=0}^\infty h\bigl(\frac{a}{a + k + x}\bigr) \frac{a}{(a + k + x)^2} =
\frac{1}{a + x} = h(x)$. -/
theorem example_4_kuzmin_U {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let h : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) + t)
    ∑' k : ℕ, h ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) *
        ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x) ^ 2) = h x := by
  intro h
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hterm : (fun k : ℕ ↦ h ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) *
      ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x) ^ 2)) =
      fun k : ℕ ↦ (1 / (((a : ℝ) + x) + (k : ℝ) * 1) -
        1 / (((a : ℝ) + x) + ((k + 1 : ℕ) : ℝ) * 1)) := by
    ext k
    dsimp only [h]
    have hd1 : (a : ℝ) + (k : ℝ) + x ≠ 0 := by positivity
    have hd2 : ((a : ℝ) + x) + (k : ℝ) * 1 ≠ 0 := by positivity
    have hd3 : ((a : ℝ) + x) + ((k + 1 : ℕ) : ℝ) * 1 ≠ 0 := by positivity
    have hden : (a : ℝ) + (a : ℝ) / ((a : ℝ) + (k : ℝ) + x) =
        ((a : ℝ) * ((a : ℝ) + (k : ℝ) + x) + (a : ℝ)) / ((a : ℝ) + (k : ℝ) + x) :=
      add_div' _ _ _ hd1
    have hnum_ne : (a : ℝ) * ((a : ℝ) + (k : ℝ) + x) + (a : ℝ) ≠ 0 := by positivity
    rw [hden, one_div_div, div_mul_div_comm,
      div_sub_div _ _ hd2 hd3,
      div_eq_div_iff (mul_ne_zero hnum_ne (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd3)]
    push_cast
    ring
  rw [hterm, tsum_recip_arith_prog (by positivity) zero_lt_one]

/-- **Example 4 (derived invariant density for $Z = S \circ T$)**:
Applying the pushforward formula $g(x) = \sum_{m=1}^\infty h(\zeta_m(x)) \lvert \zeta'_m(x) \rvert$
with $\zeta_m(x) = 1/(m + x)$ and $h(x) = 1/(a + x)$ yields
$g(x) = \sum_{m=1}^\infty \frac{1}{(a m + 1 + a x)(m + x)}$. -/
theorem example_4_density_Z {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let h : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) + t)
    Summable (fun k : ℕ ↦
      1 / (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x) * (((k + 1 : ℕ) : ℝ) + x))) ∧
    ∑' k : ℕ, h (1 / (((k + 1 : ℕ) : ℝ) + x)) * (1 / (((k + 1 : ℕ) : ℝ) + x) ^ 2) =
      ∑' k : ℕ, 1 /
        (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x) * (((k + 1 : ℕ) : ℝ) + x)) := by
  intro h
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine ⟨?_, ?_⟩
  · have hs := summable_inv_linear_prod ha_pos (by positivity : 0 < (a : ℝ) + 1 + (a : ℝ) * x)
      zero_lt_one (by positivity : 0 < 1 + x)
    refine hs.congr fun k ↦ ?_
    push_cast
    ring_nf
  · refine tsum_congr fun k ↦ ?_
    dsimp only [h]
    have hd1 : ((k + 1 : ℕ) : ℝ) + x ≠ 0 := by positivity
    have hd2 : (a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x ≠ 0 := by positivity
    have hden : (a : ℝ) + 1 / (((k + 1 : ℕ) : ℝ) + x) =
        ((a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1) / (((k + 1 : ℕ) : ℝ) + x) :=
      add_div' _ _ _ hd1
    have hnum_ne : (a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1 ≠ 0 := by positivity
    rw [hden, one_div_div, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hnum_ne (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd1)]
    ring

/-- **Example 4 (Kuzmin verification for $Z = S \circ T$)**:
For $a \ge 2$ and $x > 0$, the series density
$g(x) = \sum_{m=1}^\infty \frac{1}{(a m + 1 + a x)(m + x)}$ satisfies Kuzmin's equation
$\sum_{j=0}^{a-1} \sum_{m=1}^\infty g\bigl(\frac{j(m + x) + 1}{a(m + x)}\bigr)
\frac{1}{a(m + x)^2} = g(x)$. -/
theorem example_4_kuzmin_Z {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let g : ℝ → ℝ := fun t ↦
      ∑' r : ℕ, 1 / (((a : ℝ) * ((r + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * t) *
        (((r + 1 : ℕ) : ℝ) + t))
    ∑' k : ℕ, (∑ j ∈ Finset.range a,
      g (((j : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1) / ((a : ℝ) * (((k + 1 : ℕ) : ℝ) + x))) *
        (1 / ((a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) ^ 2))) = g x := by
  intro g
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine tsum_congr fun k ↦ ?_
  set m : ℝ := ((k + 1 : ℕ) : ℝ) + x
  have hm : 0 < m := by positivity
  have hinner : (∑ j ∈ Finset.range a,
      g (((j : ℝ) * m + 1) / ((a : ℝ) * m)) * (1 / ((a : ℝ) * m ^ 2))) =
      (1 / m) * ∑' n : ℕ, (1 / (((a : ℝ) * m + 1) + (n : ℝ) * m) -
        1 / (((a : ℝ) * m + 1) + ((n + 1 : ℕ) : ℝ) * m)) := by
    have hterm_jr (j : ℕ) :
        g (((j : ℝ) * m + 1) / ((a : ℝ) * m)) * (1 / ((a : ℝ) * m ^ 2)) =
        ∑' r : ℕ, (1 / m) * (1 / (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m)) := by
      dsimp only [g]
      rw [← tsum_mul_right]
      refine tsum_congr fun r ↦ ?_
      have hd1 : (a : ℝ) * m ≠ 0 := by positivity
      have hm_eq : m = ((k + 1 : ℕ) : ℝ) + x := rfl
      have hf1 : (a : ℝ) * ((r + 1 : ℕ) : ℝ) + 1 +
          (a : ℝ) * (((j : ℝ) * m + 1) / ((a : ℝ) * m)) =
          (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m) / m := by
        rw [mul_div, add_div' _ _ _ hd1, div_eq_div_iff hd1 (ne_of_gt hm)]
        push_cast; rw [hm_eq]; ring
      have hf2 : ((r + 1 : ℕ) : ℝ) + (((j : ℝ) * m + 1) / ((a : ℝ) * m)) =
          (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) / ((a : ℝ) * m) := by
        rw [add_div' _ _ _ hd1]; push_cast; rw [hm_eq]; ring
      rw [hf1, hf2]
      field_simp (discharger := positivity); push_cast; ring
    simp_rw [hterm_jr]
    have hsum_all : Summable fun n : ℕ ↦
        (1 / (((a : ℝ) * m + 1) + (n : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((n + 1 : ℕ) : ℝ) * m)) := by
      have hs := (summable_inv_linear_prod hm (by positivity : 0 < (a : ℝ) * m + 1)
        hm (by positivity : 0 < (a : ℝ) * m + 1 + m)).mul_left m
      refine hs.congr fun n ↦ ?_
      field_simp (discharger := positivity); push_cast; ring
    have hsplit : ∀ N : ℕ, ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range N,
        (1 / m) * (1 / (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m)) =
        (1 / m) * ∑ n ∈ Finset.range (a * N),
          (1 / (((a : ℝ) * m + 1) + (n : ℝ) * m) -
            1 / (((a : ℝ) * m + 1) + ((n + 1 : ℕ) : ℝ) * m)) := by
      intro N
      simp_rw [← Finset.mul_sum]
      congr 1
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_range_succ]
    have ha_pos_nat : 0 < a := by omega
    have ht_lhs : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range N,
        (1 / m) * (1 / (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m))) atTop
        (𝓝 (∑ j ∈ Finset.range a, ∑' r : ℕ,
          (1 / m) * (1 / (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) -
            1 / (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m)))) := by
      refine tendsto_sum_range a _ _ fun j _ ↦ ?_
      have hs_j : Summable fun r : ℕ ↦
          (1 / m) * (1 / (((a : ℝ) * m + 1) + ((a * r + j : ℕ) : ℝ) * m) -
            1 / (((a : ℝ) * m + 1) + ((a * r + j + 1 : ℕ) : ℝ) * m)) :=
        (hsum_all.comp_injective fun r₁ r₂ h ↦
          Nat.eq_of_mul_eq_mul_left ha_pos_nat (by omega)).mul_left _
      exact hs_j.hasSum.tendsto_sum_nat
    have ht_rhs : Tendsto (fun N : ℕ ↦ (1 / m) * ∑ n ∈ Finset.range (a * N),
        (1 / (((a : ℝ) * m + 1) + (n : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((n + 1 : ℕ) : ℝ) * m))) atTop
        (𝓝 ((1 / m) * ∑' n : ℕ, (1 / (((a : ℝ) * m + 1) + (n : ℝ) * m) -
          1 / (((a : ℝ) * m + 1) + ((n + 1 : ℕ) : ℝ) * m)))) :=
      (hsum_all.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_id.nsmul_atTop ha_pos_nat)).const_mul _
    simp_rw [hsplit] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  rw [hinner, tsum_recip_arith_prog (by positivity) hm, one_div_mul_one_div]
  congr 1
  simp only [m]
  push_cast
  ring

/-- **Example 4 (measure invariance for $U = T_a \circ S$ and $Z = S \circ T_a$)**:
For $a \ge 2$, let $h_4(t) = 1 / (a + t)$ and
$g_4(t) = \sum_{m=1}^\infty \frac{1}{(a m + 1 + a t)(m + t)}$, with associated measures
$\mu_U = h_4 \, dx$ and $\mu_Z = g_4 \, dx$ on $[0, 1]$. Then both $\mu_U$ and $\mu_Z$ are
strictly positive and finite, $S_* \mu_U = \mu_Z$, $U = T_a \circ S$ preserves $\mu_U$, and
$Z = S \circ T_a$ preserves $\mu_Z$. -/
theorem example_4_measurePreserving {a : ℕ} (ha : 2 ≤ a) :
    let h₄ : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) + t)
    let g₄ : ℝ → ℝ := fun t ↦
      ∑' k : ℕ, 1 /
        (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * t) * (((k + 1 : ℕ) : ℝ) + t))
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₄ x))
    let μZ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g₄ x))
    (0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤) ∧
    (0 < μZ (Icc 0 1) ∧ μZ (Icc 0 1) < ⊤) ∧
    Measure.map gaussMap μU = μZ ∧
    MeasurePreserving (aAdicMap a ∘ gaussMap) μU μU ∧
    MeasurePreserving (gaussMap ∘ aAdicMap a) μZ μZ := by
  intro h₄ g₄ μU μZ
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < a := by positivity
  have hh₄_meas : Measurable h₄ :=
    measurable_const.div (measurable_const.add measurable_id)
  have hh₄_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h₄ x := fun x hx ↦ by
    dsimp only [h₄]
    have hx0 : 0 ≤ x := hx.1
    positivity
  have hμU_pf : 0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤ :=
    measure_withDensity_Icc_pos_and_finite (c := 1 / ((a : ℝ) + 1)) (C := 1 / (a : ℝ))
      (by positivity) fun x hx ↦ by
        dsimp only [h₄]
        refine ⟨one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2]),
          one_div_le_one_div_of_le ha_pos (by linarith [hx.1])⟩
  have hsumm_g0 : Summable fun k : ℕ ↦
      1 / (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ))) := by
    have hs := summable_inv_linear_prod ha_pos (by positivity : 0 < (a : ℝ) + 1)
      zero_lt_one (by norm_num : (0 : ℝ) < 1)
    refine hs.congr fun k ↦ ?_
    push_cast
    ring_nf
  have hμZ_pf : 0 < μZ (Icc 0 1) ∧ μZ (Icc 0 1) < ⊤ := by
    refine measure_withDensity_Icc_pos_and_finite
      (c := 1 / (((a : ℝ) + 1 + (a : ℝ)) * 2))
      (C := ∑' k : ℕ, 1 / (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ))))
      (by positivity) fun x hx ↦ ?_
    dsimp only [g₄]
    have hsumm_gx : Summable fun k : ℕ ↦
        1 / (((a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x) * (((k + 1 : ℕ) : ℝ) + x)) := by
      have hs := summable_inv_linear_prod ha_pos
        (by nlinarith [hx.1] : 0 < (a : ℝ) + 1 + (a : ℝ) * x)
        zero_lt_one (by linarith [hx.1] : 0 < 1 + x)
      refine hs.congr fun k ↦ ?_
      push_cast
      ring_nf
    refine ⟨?_, ?_⟩
    · have hle := hsumm_gx.le_tsum 0 fun k _ ↦ by
        have hx0 : 0 ≤ x := hx.1
        positivity
      have hterm0 : 1 / (((a : ℝ) + 1 + (a : ℝ)) * 2) ≤
          1 / (((a : ℝ) * ((0 + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x) * (((0 + 1 : ℕ) : ℝ) + x)) := by
        push_cast
        refine one_div_le_one_div_of_le ?_ ?_
        · have hx0 : 0 ≤ x := hx.1; positivity
        · exact mul_le_mul (by nlinarith [hx.2]) (by linarith [hx.2])
            (by linarith [hx.1]) (by positivity)
      exact le_trans hterm0 hle
    · refine hsumm_gx.tsum_le_tsum (fun k ↦ ?_) hsumm_g0
      have hx0 : 0 ≤ x := hx.1
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  have hmap_eq : Measure.map gaussMap μU = μZ := by
    let MS : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => ((m + 1 : ℕ) : ℝ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
    let fS : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
    let IS : ℕ → Set ℝ := fun m ↦ Ioo (fS (m + 1)) (fS m)
    have hfS_anti : Antitone fS := by
      intro i j hij
      dsimp only [fS]
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos i)
        (by exact_mod_cast Nat.succ_le_succ hij)
    have hfS_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, fS n ≤ y := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy.1
      exact ⟨n, le_of_lt (by simpa [fS] using hn)⟩
    have hIS := iUnion_Ioo_antitone_props fS (by norm_num [fS]) hfS_anti
      (fun k ↦ by positivity) hfS_lim
    have hMS_eval : ∀ m x, mobiusEval (MS m) x = 1 / (((m + 1 : ℕ) : ℝ) + x) := by
      intro m x
      simp only [mobiusEval_def, MS, Matrix.of_apply]
      ring
    have hMS_jac : ∀ m x, mobiusJacobian (MS m) x = 1 / (((m + 1 : ℕ) : ℝ) + x) ^ 2 := by
      intro m x
      simp only [mobiusJacobian_def, MS, Matrix.det_fin_two, Matrix.of_apply]
      norm_num
    refine withDensity_map_natBranch gaussMap MS IS h₄ g₄ measurable_gaussMap hh₄_meas hh₄_nn
      hIS.1 hIS.2.1 hIS.2.2.1 hIS.2.2.2 ?_ ?_ ?_ ?_
    · intro m x hx
      rw [hMS_eval]
      have hd1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have hd2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
      have hd3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      refine ⟨⟨one_div_lt_one_div_of_lt hd1 ?_, one_div_lt_one_div_of_lt hd3 ?_⟩,
        (example_4_inverse_branches ha hx).1 m⟩
      · push_cast; linarith [hx.2]
      · linarith [hx.1]
    · intro m y hy
      have hy0 : 0 < y := (hIS.2.1 m hy).1
      have hflt : 1 / ((m + 2 : ℕ) : ℝ) < y := hy.1
      have hfgt : y < 1 / ((m + 1 : ℕ) : ℝ) := hy.2
      refine ⟨1 / y - ((m + 1 : ℕ) : ℝ), ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, lt_div_iff₀ hy0]
        have h1 : y * ((m + 1 : ℕ) : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp hfgt
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hy0]
        have h2 : 1 < y * ((m + 2 : ℕ) : ℝ) := (div_lt_iff₀ (by positivity)).mp hflt
        push_cast at h2 ⊢
        linarith
      · rw [hMS_eval, add_sub_cancel, one_div_one_div]
    · intro m x hx
      simp only [MS, Matrix.of_apply]
      linarith [hx.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · intro x hx
      simp_rw [hMS_eval, hMS_jac]
      dsimp only [g₄]
      have hd := example_4_density_Z ha hx.1
      dsimp only at hd
      rw [← hd.2]
      refine Summable.hasSum ?_
      refine hd.1.congr fun k ↦ ?_
      dsimp only [h₄]
      have h1 : ((k + 1 : ℕ) : ℝ) + x ≠ 0 := by linarith [hx.1]
      have h2 : (a : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 + (a : ℝ) * x ≠ 0 := by
        have hmul1 : 0 ≤ (a : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
        have hmul2 : 0 ≤ (a : ℝ) * x := mul_nonneg (le_of_lt ha_pos) (le_of_lt hx.1)
        linarith
      have hden : (a : ℝ) + 1 / (((k + 1 : ℕ) : ℝ) + x) =
          ((a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1) / (((k + 1 : ℕ) : ℝ) + x) :=
        add_div' _ _ _ h1
      have hnum : (a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) + 1 ≠ 0 := by
        have hmul1 : 0 ≤ (a : ℝ) * (((k + 1 : ℕ) : ℝ) + x) :=
          mul_nonneg (le_of_lt ha_pos) (by linarith [hx.1])
        linarith
      rw [hden, one_div_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero hnum (pow_ne_zero 2 h1))]
      ring
  have hU_mp : MeasurePreserving (aAdicMap a ∘ gaussMap) μU μU := by
    let MU : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (a : ℝ) + (k : ℝ) | 0, 1 => 1 | 1, 0 => (a : ℝ) | 1, 1 => 0
    let fU : ℕ → ℝ := fun k ↦ (a : ℝ) / ((a + k : ℕ) : ℝ)
    let IU : ℕ → Set ℝ := fun k ↦ Ioo (fU (k + 1)) (fU k)
    have hfU0 : fU 0 = 1 := by
      dsimp only [fU]
      simp [ne_of_gt ha_pos]
    have hfU_anti : Antitone fU := by
      intro i j hij
      dsimp only [fU]
      exact div_le_div_of_nonneg_left (le_of_lt ha_pos)
        (by exact_mod_cast (by omega : 0 < a + i))
        (by exact_mod_cast (by omega : a + i ≤ a + j))
    have hfU_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, fU n ≤ y := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hy.1 ha_pos)
      refine ⟨n + 1, le_of_lt ?_⟩
      dsimp only [fU]
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < a + (n + 1)))]
      have hn_cast : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < y / (a : ℝ) := by
        push_cast; exact hn
      have hn' : 1 < (((n + 1 : ℕ) : ℝ) * (y / (a : ℝ))) :=
        (div_lt_iff₀' (by positivity)).mp hn_cast
      have hn'' : (a : ℝ) < ((n + 1 : ℕ) : ℝ) * y := by
        have hmul := mul_lt_mul_of_pos_left hn' ha_pos
        field_simp [ne_of_gt ha_pos] at hmul
        linarith
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((a + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ a + (n + 1))
      have hmul2 : ((n + 1 : ℕ) : ℝ) * y ≤ ((a + (n + 1) : ℕ) : ℝ) * y :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hy.1)
      linarith
    have hIU := iUnion_Ioo_antitone_props fU hfU0 hfU_anti (fun k ↦ by positivity) hfU_lim
    have hMU_eval : ∀ k x, mobiusEval (MU k) x = (a : ℝ) / ((a : ℝ) + (k : ℝ) + x) := by
      intro k x
      simp only [mobiusEval_def, MU, Matrix.of_apply]
      ring
    have hMU_jac : ∀ k x, mobiusJacobian (MU k) x = (a : ℝ) / ((a : ℝ) + (k : ℝ) + x) ^ 2 := by
      intro k x
      simp only [mobiusJacobian_def, MU, Matrix.det_fin_two, Matrix.of_apply]
      rw [show ((a : ℝ) + (k : ℝ)) * 0 - 1 * (a : ℝ) = -(a : ℝ) by ring, abs_neg,
        abs_of_pos ha_pos, one_mul]
    refine measurePreserving_of_kuzmin_natBranch (aAdicMap a ∘ gaussMap) MU IU h₄
      ((measurable_aAdicMap a).comp measurable_gaussMap) hh₄_meas hh₄_nn
      hIU.1 hIU.2.1 hIU.2.2.1 hIU.2.2.2 ?_ ?_ ?_ ?_
    · intro k x hx
      rw [hMU_eval, Function.comp_apply]
      have hd1 : (0 : ℝ) < (a : ℝ) + (k : ℝ) + x := by linarith [hx.1]
      have hd2 : (0 : ℝ) < ((a + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + k)
      refine ⟨⟨div_lt_div_of_pos_left ha_pos hd1 ?_, div_lt_div_of_pos_left ha_pos hd2 ?_⟩,
        (example_4_inverse_branches ha hx).2.1 k⟩
      · push_cast; linarith [hx.2]
      · push_cast; linarith [hx.1]
    · intro k y hy
      have hy0 : 0 < y := (hIU.2.1 k hy).1
      have hflt : (a : ℝ) / ((a + (k + 1) : ℕ) : ℝ) < y := hy.1
      have hfgt : y < (a : ℝ) / ((a + k : ℕ) : ℝ) := hy.2
      refine ⟨(a : ℝ) / y - ((a : ℝ) + (k : ℝ)), ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, lt_div_iff₀ hy0]
        have h1 : y * ((a + k : ℕ) : ℝ) < (a : ℝ) :=
          (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < a + k))).mp hfgt
        push_cast at h1
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hy0]
        have h2 : (a : ℝ) < y * ((a + (k + 1) : ℕ) : ℝ) :=
          (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < a + (k + 1)))).mp hflt
        push_cast at h2
        linarith
      · rw [hMU_eval, add_sub_cancel, div_div_cancel₀ (ne_of_gt ha_pos)]
    · intro k x hx
      simp only [MU, Matrix.of_apply]
      linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · intro x hx
      simp_rw [hMU_eval, hMU_jac]
      have hterm : (fun k : ℕ ↦ h₄ ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x)) *
          ((a : ℝ) / ((a : ℝ) + (k : ℝ) + x) ^ 2)) =
          fun k : ℕ ↦ 1 / (((a : ℝ) + x) + (k : ℝ) * 1) -
            1 / (((a : ℝ) + x) + ((k + 1 : ℕ) : ℝ) * 1) := by
        ext k
        dsimp only [h₄]
        have hd1 : (a : ℝ) + (k : ℝ) + x ≠ 0 := by linarith [hx.1]
        have hd2 : ((a : ℝ) + x) + (k : ℝ) * 1 ≠ 0 := by linarith [hx.1]
        have hd3 : ((a : ℝ) + x) + ((k + 1 : ℕ) : ℝ) * 1 ≠ 0 := by
          push_cast; linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hden : (a : ℝ) + (a : ℝ) / ((a : ℝ) + (k : ℝ) + x) =
            ((a : ℝ) * ((a : ℝ) + (k : ℝ) + x) + (a : ℝ)) / ((a : ℝ) + (k : ℝ) + x) :=
          add_div' _ _ _ hd1
        have hnum_ne : (a : ℝ) * ((a : ℝ) + (k : ℝ) + x) + (a : ℝ) ≠ 0 := by
          have hmul : 0 ≤ (a : ℝ) * ((a : ℝ) + (k : ℝ) + x) :=
            mul_nonneg (le_of_lt ha_pos) (le_of_lt (by linarith [hx.1]))
          linarith
        rw [hden, one_div_div, div_mul_div_comm, div_sub_div _ _ hd2 hd3,
          div_eq_div_iff (mul_ne_zero hnum_ne (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd3)]
        push_cast
        ring
      rw [hterm]
      simpa [h₄] using hasSum_recip_arith_prog (by linarith [hx.1] : 0 < (a : ℝ) + x) zero_lt_one
  have hZ_mp : MeasurePreserving (gaussMap ∘ aAdicMap a) μZ μZ := by
    rw [← hmap_eq]
    exact theorem_4_pushforward (measurable_gaussMap.comp (measurable_aAdicMap a))
      measurable_gaussMap rfl hU_mp
  exact ⟨hμU_pf, hμZ_pf, hmap_eq, hU_mp, hZ_mp⟩

end Example4

section Example5

/-- **Example 5 (pointwise formulas and right-inverse branches for $U = T \circ S$ and
$Z = S \circ T$)**: For $S(x) = x/(1 - x) - \lfloor x/(1 - x) \rfloor$ (`renyiMap`) and
$T(x) = a x - \lfloor a x \rfloor$ (`aAdicMap a`) with $a \ge 2$:
- $U(x) = T(S(x)) = a(x/(1 - x) - k) - \lfloor a(x/(1 - x) - k) \rfloor$ ($k = \lfloor x/(1 - x)
  \rfloor$) for $x \neq 1$;
- $Z(x) = S(T(x)) = (a x - j)/(1 - a x + j) - \lfloor (a x - j)/(1 - a x + j) \rfloor$
  ($j = \lfloor a x \rfloor$) when $a x - j \neq 1$;
- the inverse branches $\zeta_m(x) = (m + x)/(m + 1 + x)$ ($m \in \mathbb{N}$) of $S$ and
  $V_n(x) = (n + x)/(n + a + x)$ ($n \in \mathbb{N}$) of $U = T \circ S$ satisfy
  $S(\zeta_m(x)) = x$ and $U(V_n(x)) = x$ for $0 \le x < 1$. -/
theorem example_5_pointwise {a : ℕ} (ha : 2 ≤ a) {x : ℝ} :
    (x ≠ 1 →
      let k := ⌊x / (1 - x)⌋
      aAdicMap a (renyiMap x) =
        (a : ℝ) * (x / (1 - x) - (k : ℝ)) -
          (⌊(a : ℝ) * (x / (1 - x) - (k : ℝ))⌋ : ℝ)) ∧
    (aAdicMap a x ≠ 1 →
      let j := ⌊(a : ℝ) * x⌋
      renyiMap (aAdicMap a x) =
        ((a : ℝ) * x - (j : ℝ)) / (1 - (a : ℝ) * x + (j : ℝ)) -
          (⌊((a : ℝ) * x - (j : ℝ)) / (1 - (a : ℝ) * x + (j : ℝ))⌋ : ℝ)) ∧
    (0 ≤ x → x < 1 →
      (∀ m : ℕ, renyiMap (((m : ℝ) + x) / ((m : ℝ) + 1 + x)) = x) ∧
      (∀ n : ℕ, aAdicMap a (renyiMap (((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x))) = x)) := by
  refine ⟨fun hx1 ↦ ?_, fun hTx1 ↦ ?_, fun hx0 hx1 ↦ ⟨fun m ↦ ?_, fun n ↦ ?_⟩⟩
  · simp only [aAdicMap, renyiMap, hx1, ↓reduceIte]
  · intro j
    dsimp only [renyiMap, aAdicMap, j] at hTx1 ⊢
    simp only [hTx1, ↓reduceIte]
    have heq : 1 - ((a : ℝ) * x - (⌊(a : ℝ) * x⌋ : ℝ)) =
        1 - (a : ℝ) * x + (⌊(a : ℝ) * x⌋ : ℝ) := by ring
    rw [heq]
  · set y : ℝ := ((m : ℝ) + x) / ((m : ℝ) + 1 + x)
    have hden : (m : ℝ) + 1 + x ≠ 0 := by positivity
    have hy1 : y ≠ 1 := by
      intro hy
      rw [div_eq_one_iff_eq hden] at hy
      linarith
    have hquot : y / (1 - y) = (m : ℝ) + x := by
      dsimp only [y]
      field_simp [hden]
      ring
    have hfl : ⌊(m : ℝ) + x⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [renyiMap, hy1, ↓reduceIte, hquot, hfl]
    push_cast
    ring
  · set z : ℝ := ((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x)
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
    have hden : (n : ℝ) + (a : ℝ) + x ≠ 0 := by positivity
    have hz1 : z ≠ 1 := by
      intro hz
      rw [div_eq_one_iff_eq hden] at hz
      linarith
    have hquot : z / (1 - z) = ((n : ℝ) + x) / (a : ℝ) := by
      dsimp only [z]
      field_simp [hden, ha_ne]
      ring
    set q : ℕ := n / a
    set r : ℕ := n % a
    have hdiv_nat : n = a * q + r := (Nat.div_add_mod n a).symm
    have hr_lt : r < a := Nat.mod_lt n (by omega)
    have hr_le : (r : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hr_lt
    have hdecomp : ((n : ℝ) + x) / (a : ℝ) = (q : ℝ) + ((r : ℝ) + x) / (a : ℝ) := by
      have hn_real : (n : ℝ) = (a : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_nat
      rw [hn_real]
      field_simp [ha_ne]
      ring
    have hfl1 : ⌊((n : ℝ) + x) / (a : ℝ)⌋ = (q : ℤ) := by
      rw [hdecomp, Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩
      · have : 0 ≤ ((r : ℝ) + x) / (a : ℝ) := by positivity
        linarith
      · have hlt1 : ((r : ℝ) + x) / (a : ℝ) < 1 := by
          rw [div_lt_one ha_pos]
          linarith
        linarith
    have hrenyi : renyiMap z = ((r : ℝ) + x) / (a : ℝ) := by
      simp only [renyiMap, hz1, ↓reduceIte, hquot, hfl1]
      rw [hdecomp]
      push_cast
      ring
    have hmul : (a : ℝ) * renyiMap z = (r : ℝ) + x := by
      rw [hrenyi, mul_div_cancel₀ _ ha_ne]
    have hfl2 : ⌊(r : ℝ) + x⌋ = (r : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [aAdicMap, hmul, hfl2]
    push_cast
    ring

/-- **Example 5 (right-inverse branches for $Z = S \circ T$)**:
For $a \ge 2$, $x \in [0, 1)$, $m \in \mathbb{N}$, and $0 \le j < a$, the branch
$W_{m,j}(x) = (j(m + 1 + x) + m + x)/(a(m + 1 + x))$ is a right-inverse branch of
$Z = \mathrm{renyiMap} \circ \mathrm{aAdicMap}\ a$. -/
theorem example_5_inverse_branches_Z {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ m : ℕ, ∀ j < a,
      renyiMap (aAdicMap a (((j : ℝ) * ((m : ℝ) + 1 + x) + (m : ℝ) + x) /
        ((a : ℝ) * ((m : ℝ) + 1 + x)))) = x := by
  intro m j _hj
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
  set s : ℝ := (m : ℝ) + 1 + x
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hmul : (a : ℝ) * (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) =
      (j : ℝ) + ((m : ℝ) + x) / s := by
    field_simp [ha_ne, hs_ne]
    ring
  have hfl : ⌊(j : ℝ) + ((m : ℝ) + x) / s⌋ = (j : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((m : ℝ) + x) / s := by positivity
      linarith
    · have hlt : ((m : ℝ) + x) / s < 1 := by
        rw [div_lt_one hs_pos]
        dsimp only [s]
        linarith
      linarith
  have haAdic : aAdicMap a (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) =
      ((m : ℝ) + x) / ((m : ℝ) + 1 + x) := by
    simp only [aAdicMap, hmul, hfl]
    push_cast
    dsimp only [s]
    ring
  rw [haAdic]
  exact ((example_5_pointwise ha).2.2 hx0 hx1).1 m

/-- **Example 5 (Kuzmin equation for $U = T \circ S$ with density $h(x) = 1/(a - 1 + x)$)**:
For $a \ge 2$ and $x > 0$, summing over all inverse branches $V_n(x) = (n + x)/(n + a + x)$
($n \ge 0$) of $U$ gives
$\sum_{n=0}^\infty h\bigl(\frac{n + x}{n + a + x}\bigr) \frac{a}{(n + a + x)^2} =
\frac{1}{a - 1 + x} = h(x)$. -/
theorem example_5_kuzmin_U {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let h : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) - 1 + t)
    ∑' n : ℕ, h (((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x)) *
        ((a : ℝ) / ((n : ℝ) + (a : ℝ) + x) ^ 2) = h x := by
  intro h
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hterm : (fun n : ℕ ↦ h (((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x)) *
      ((a : ℝ) / ((n : ℝ) + (a : ℝ) + x) ^ 2)) =
      fun n : ℕ ↦ (1 / (((a : ℝ) - 1 + x) + (n : ℝ) * 1) -
        1 / (((a : ℝ) - 1 + x) + ((n + 1 : ℕ) : ℝ) * 1)) := by
    ext n
    dsimp only [h]
    have hd1 : (n : ℝ) + (a : ℝ) + x ≠ 0 := by positivity
    have hd2 : ((a : ℝ) - 1 + x) + (n : ℝ) * 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd3 : ((a : ℝ) - 1 + x) + ((n + 1 : ℕ) : ℝ) * 1 ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : (a : ℝ) - 1 + ((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x) =
        (((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) + ((n : ℝ) + x)) / ((n : ℝ) + (a : ℝ) + x) :=
      add_div' _ _ _ hd1
    have hnum_ne : ((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) + ((n : ℝ) + x) ≠ 0 := by
      have : 0 ≤ ((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) := by nlinarith
      linarith
    rw [hden, one_div_div, div_mul_div_comm,
      div_sub_div _ _ hd2 hd3,
      div_eq_div_iff (mul_ne_zero hnum_ne (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd3)]
    push_cast; ring
  rw [hterm, tsum_recip_arith_prog (by linarith) zero_lt_one]

/-- **Example 5 (derived invariant density for $Z = S \circ T$)**:
Applying the pushforward formula $g(x) = \sum_{m=0}^\infty h(\zeta_m(x)) \lvert \zeta'_m(x) \rvert$
with $\zeta_m(x) = (m + x)/(m + 1 + x)$ and $h(x) = 1/(a - 1 + x)$ yields
$g(x) = \sum_{m=0}^\infty \frac{1}{(a m + a - 1 + a x)(m + 1 + x)}$. -/
theorem example_5_density_Z {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let h : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) - 1 + t)
    Summable (fun m : ℕ ↦
      1 / (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x) * ((m : ℝ) + 1 + x))) ∧
    ∑' m : ℕ, h (((m : ℝ) + x) / ((m : ℝ) + 1 + x)) * (1 / ((m : ℝ) + 1 + x) ^ 2) =
      ∑' m : ℕ, 1 / (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x) * ((m : ℝ) + 1 + x)) := by
  intro h
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨?_, ?_⟩
  · have hs := summable_inv_linear_prod (by linarith : (0 : ℝ) < a)
      (by nlinarith : 0 < (a : ℝ) - 1 + (a : ℝ) * x) zero_lt_one (by positivity : 0 < 1 + x)
    refine hs.congr fun m ↦ ?_
    ring_nf
  · refine tsum_congr fun m ↦ ?_
    dsimp only [h]
    have hd1 : (m : ℝ) + 1 + x ≠ 0 := by positivity
    have hd2 : (a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x ≠ 0 := by
      have : 0 ≤ (a : ℝ) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      nlinarith
    have hden : (a : ℝ) - 1 + ((m : ℝ) + x) / ((m : ℝ) + 1 + x) =
        (((a : ℝ) - 1) * ((m : ℝ) + 1 + x) + ((m : ℝ) + x)) / ((m : ℝ) + 1 + x) :=
      add_div' _ _ _ hd1
    have hnum_ne : ((a : ℝ) - 1) * ((m : ℝ) + 1 + x) + ((m : ℝ) + x) ≠ 0 := by
      have : 0 ≤ ((a : ℝ) - 1) * ((m : ℝ) + 1 + x) := by nlinarith
      linarith
    rw [hden, one_div_div, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hnum_ne (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd1)]
    ring

/-- **Example 5 (Kuzmin verification for $Z = S \circ T$)**:
For $a \ge 2$ and $x > 0$, the series density
$g(x) = \sum_{m=0}^\infty \frac{1}{(a m + a - 1 + a x)(m + 1 + x)}$ satisfies Kuzmin's
equation $\sum_{j=0}^{a-1} \sum_{m=0}^\infty g\bigl(\frac{j(m + 1 + x) + m + x}{a(m + 1 + x)}
\bigr) \frac{1}{a(m + 1 + x)^2} = g(x)$. -/
theorem example_5_kuzmin_Z {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    let g : ℝ → ℝ := fun t ↦
      ∑' r : ℕ, 1 / (((a : ℝ) * (r : ℝ) + (a : ℝ) - 1 + (a : ℝ) * t) * ((r : ℝ) + 1 + t))
    ∑' m : ℕ, (∑ j ∈ Finset.range a,
      g (((j : ℝ) * ((m : ℝ) + 1 + x) + (m : ℝ) + x) / ((a : ℝ) * ((m : ℝ) + 1 + x))) *
        (1 / ((a : ℝ) * ((m : ℝ) + 1 + x) ^ 2))) = g x := by
  intro g
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  refine tsum_congr fun m ↦ ?_
  set s : ℝ := (m : ℝ) + 1 + x
  have hs : 0 < s := by positivity
  have hs1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have has2 : 2 ≤ (a : ℝ) * s := by nlinarith
  have hc : 0 < (a : ℝ) * s - 1 := by linarith
  have hinner : (∑ j ∈ Finset.range a,
      g (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) * (1 / ((a : ℝ) * s ^ 2))) =
      (1 / s) * ∑' n : ℕ, (1 / (((a : ℝ) * s - 1) + (n : ℝ) * s) -
        1 / (((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s)) := by
    have hterm_jr (j : ℕ) :
        g (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) * (1 / ((a : ℝ) * s ^ 2)) =
        ∑' r : ℕ, (1 / s) * (1 / (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s)) := by
      dsimp only [g]
      rw [← tsum_mul_right]
      refine tsum_congr fun r ↦ ?_
      have hd1 : (a : ℝ) * s ≠ 0 := by positivity
      have hd2 : 0 < ((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s := by
        have : 0 ≤ ((a * r + j : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs)
        linarith
      have hd3 : 0 < ((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s := by
        have : 0 ≤ ((a * r + j + 1 : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs)
        linarith
      have hf1 : (a : ℝ) * (r : ℝ) + (a : ℝ) - 1 +
          (a : ℝ) * (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) =
          (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) / s := by
        rw [mul_div, add_div' _ _ _ hd1, div_eq_div_iff hd1 (ne_of_gt hs)]
        have hs_eq : s = (m : ℝ) + 1 + x := rfl
        push_cast; rw [hs_eq]; ring
      have hf2 : (r : ℝ) + 1 + (((j : ℝ) * s + (m : ℝ) + x) / ((a : ℝ) * s)) =
          (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s) / ((a : ℝ) * s) := by
        rw [add_div' _ _ _ hd1]
        have hs_eq : s = (m : ℝ) + 1 + x := rfl
        push_cast; rw [hs_eq]; ring
      rw [hf1, hf2]
      field_simp; push_cast; ring
    simp_rw [hterm_jr]
    have hsum_all : Summable fun n : ℕ ↦
        (1 / (((a : ℝ) * s - 1) + (n : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s)) := by
      have hsumm := (summable_inv_linear_prod hs hc hs
        (by linarith : 0 < (a : ℝ) * s - 1 + s)).mul_left s
      refine hsumm.congr fun n ↦ ?_
      have hd2 : 0 < ((a : ℝ) * s - 1) + (n : ℝ) * s := by
        have : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs)
        linarith
      have hd3 : 0 < ((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s := by
        have : 0 ≤ ((n + 1 : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs)
        linarith
      rw [div_sub_div _ _ (ne_of_gt hd2) (ne_of_gt hd3)]
      congr 1 <;> (push_cast; ring)
    have hsplit : ∀ N : ℕ, ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range N,
        (1 / s) * (1 / (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s)) =
        (1 / s) * ∑ n ∈ Finset.range (a * N),
          (1 / (((a : ℝ) * s - 1) + (n : ℝ) * s) -
            1 / (((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s)) := by
      intro N
      simp_rw [← Finset.mul_sum]
      congr 1
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_range_succ]
    have ha_pos_nat : 0 < a := by omega
    have ht_lhs : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range N,
        (1 / s) * (1 / (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s))) atTop
        (𝓝 (∑ j ∈ Finset.range a, ∑' r : ℕ,
          (1 / s) * (1 / (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) -
            1 / (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s)))) := by
      refine tendsto_sum_range a _ _ fun j _ ↦ ?_
      have hs_j : Summable fun r : ℕ ↦
          (1 / s) * (1 / (((a : ℝ) * s - 1) + ((a * r + j : ℕ) : ℝ) * s) -
            1 / (((a : ℝ) * s - 1) + ((a * r + j + 1 : ℕ) : ℝ) * s)) :=
        (hsum_all.comp_injective fun r₁ r₂ h ↦
          Nat.eq_of_mul_eq_mul_left ha_pos_nat (by omega)).mul_left _
      exact hs_j.hasSum.tendsto_sum_nat
    have ht_rhs : Tendsto (fun N : ℕ ↦ (1 / s) * ∑ n ∈ Finset.range (a * N),
        (1 / (((a : ℝ) * s - 1) + (n : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s))) atTop
        (𝓝 ((1 / s) * ∑' n : ℕ, (1 / (((a : ℝ) * s - 1) + (n : ℝ) * s) -
          1 / (((a : ℝ) * s - 1) + ((n + 1 : ℕ) : ℝ) * s)))) :=
      (hsum_all.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_id.nsmul_atTop ha_pos_nat)).const_mul _
    simp_rw [hsplit] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  rw [hinner, tsum_recip_arith_prog hc hs, one_div_mul_one_div]
  congr 1
  simp only [s]
  ring

/-- **Example 5 (measure invariance for $U = T_a \circ S$ and $Z = S \circ T_a$)**:
For $a \ge 2$, let $h_5(t) = 1 / (a - 1 + t)$ and
$g_5(t) = \sum_{m=0}^\infty \frac{1}{(a m + a - 1 + a t)(m + 1 + t)}$, with associated measures
$\mu_U = h_5 \, dx$ and $\mu_Z = g_5 \, dx$ on $[0, 1]$. Then both $\mu_U$ and $\mu_Z$ are
strictly positive and finite, $S_* \mu_U = \mu_Z$, $U = T_a \circ S$ preserves $\mu_U$, and
$Z = S \circ T_a$ preserves $\mu_Z$. -/
theorem example_5_measurePreserving {a : ℕ} (ha : 2 ≤ a) :
    let h₅ : ℝ → ℝ := fun t ↦ 1 / ((a : ℝ) - 1 + t)
    let g₅ : ℝ → ℝ := fun t ↦
      ∑' m : ℕ, 1 /
        (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * t) * ((m : ℝ) + 1 + t))
    let μU := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h₅ x))
    let μZ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g₅ x))
    (0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤) ∧
    (0 < μZ (Icc 0 1) ∧ μZ (Icc 0 1) < ⊤) ∧
    Measure.map renyiMap μU = μZ ∧
    MeasurePreserving (aAdicMap a ∘ renyiMap) μU μU ∧
    MeasurePreserving (renyiMap ∘ aAdicMap a) μZ μZ := by
  intro h₅ g₅ μU μZ
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < a := by positivity
  have hh₅_meas : Measurable h₅ :=
    measurable_const.div ((measurable_const.sub measurable_const).add measurable_id)
  have hh₅_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h₅ x := fun x hx ↦ by
    dsimp only [h₅]
    have : (0 : ℝ) < (a : ℝ) - 1 + x := by linarith [hx.1]
    exact le_of_lt (one_div_pos.mpr this)
  have hμU_pf : 0 < μU (Icc 0 1) ∧ μU (Icc 0 1) < ⊤ :=
    measure_withDensity_Icc_pos_and_finite (c := 1 / (a : ℝ)) (C := 1 / ((a : ℝ) - 1))
      (by positivity) fun x hx ↦ by
        dsimp only [h₅]
        refine ⟨one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2]),
          one_div_le_one_div_of_le (by linarith) (by linarith [hx.1])⟩
  have hsumm_g0 : Summable fun m : ℕ ↦
      1 / (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1) * ((m : ℝ) + 1)) := by
    have hs := summable_inv_linear_prod ha_pos (by linarith : 0 < (a : ℝ) - 1)
      zero_lt_one (by norm_num : (0 : ℝ) < 1)
    refine hs.congr fun m ↦ ?_
    ring_nf
  have hμZ_pf : 0 < μZ (Icc 0 1) ∧ μZ (Icc 0 1) < ⊤ := by
    refine measure_withDensity_Icc_pos_and_finite
      (c := 1 / (((a : ℝ) - 1 + (a : ℝ)) * 2))
      (C := ∑' m : ℕ, 1 / (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1) * ((m : ℝ) + 1)))
      (div_pos zero_lt_one (by linarith)) fun x hx ↦ ?_
    dsimp only [g₅]
    have hsumm_gx : Summable fun m : ℕ ↦
        1 / (((a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x) * ((m : ℝ) + 1 + x)) := by
      have hs := summable_inv_linear_prod ha_pos (by nlinarith [hx.1] : 0 < (a : ℝ) - 1 +
        (a : ℝ) * x)
        zero_lt_one (by linarith [hx.1] : 0 < 1 + x)
      refine hs.congr fun m ↦ ?_
      ring_nf
    refine ⟨?_, ?_⟩
    · have hle := hsumm_gx.le_tsum 0 fun m _ ↦ by
        have hm0 : (0 : ℝ) ≤ (a : ℝ) * (m : ℝ) := by positivity
        have hx0 : 0 ≤ (a : ℝ) * x := mul_nonneg (le_of_lt ha_pos) hx.1
        have hp1 : 0 < (a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x := by linarith
        have hp2 : 0 < (m : ℝ) + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
        positivity
      have hterm0 : 1 / (((a : ℝ) - 1 + (a : ℝ)) * 2) ≤
          1 / (((a : ℝ) * ((0 : ℕ) : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x) *
            (((0 : ℕ) : ℝ) + 1 + x)) := by
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have hx_pos : 0 < (a : ℝ) - 1 + (a : ℝ) * x := by nlinarith [hx.1]
        refine one_div_le_one_div_of_le (mul_pos hx_pos (by linarith [hx.1])) ?_
        exact mul_le_mul (by nlinarith [hx.2]) (by linarith [hx.2]) (by linarith [hx.1])
          (by linarith)
      exact le_trans hterm0 hle
    · refine hsumm_gx.tsum_le_tsum (fun m ↦ ?_) hsumm_g0
      have hm0 : (0 : ℝ) ≤ (a : ℝ) * (m : ℝ) := by positivity
      have hp1 : 0 < (a : ℝ) * (m : ℝ) + (a : ℝ) - 1 := by linarith
      have hp2 : 0 < (m : ℝ) + 1 := by positivity
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (by nlinarith [hx.1]) (by linarith [hx.1]) (by positivity)
        (by nlinarith [hx.1])
  have hmap_eq : Measure.map renyiMap μU = μZ := by
    let MS : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => ((m + 1 : ℕ) : ℝ) | 0, 1 => 1 | 1, 0 => (m : ℝ) | 1, 1 => 1
    let fS : ℕ → ℝ := fun m ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)
    let IS : ℕ → Set ℝ := fun m ↦ Ioo (fS m) (fS (m + 1))
    have hfS_mono : Monotone fS := by
      intro i j hij
      dsimp only [fS]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    have hfS_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, y ≤ fS n := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy.2)
      refine ⟨n + 1, ?_⟩
      dsimp only [fS]
      rw [le_div_iff₀ (by positivity)]
      have hn_cast : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 - y := by push_cast; exact hn
      have hn' : 1 < (((n + 1 : ℕ) : ℝ) * (1 - y)) := (div_lt_iff₀' (by positivity)).mp hn_cast
      push_cast at hn' ⊢
      nlinarith [hy.2]
    have hIS := iUnion_Ioo_monotone_props fS (by simp [fS]) hfS_mono
      (fun k ↦ div_le_one_of_le₀ (by push_cast; linarith) (by positivity)) hfS_lim
    have hMS_eval : ∀ m x, mobiusEval (MS m) x = ((m : ℝ) + x) / ((m : ℝ) + 1 + x) := by
      intro m x
      simp only [mobiusEval_def, MS, Matrix.of_apply]
      push_cast; ring
    have hMS_jac : ∀ m x, mobiusJacobian (MS m) x = 1 / ((m : ℝ) + 1 + x) ^ 2 := by
      intro m x
      simp only [mobiusJacobian_def, MS, Matrix.det_fin_two, Matrix.of_apply]
      have hdet : ((m + 1 : ℕ) : ℝ) * 1 - 1 * (m : ℝ) = 1 := by push_cast; ring
      rw [hdet, abs_one]
      push_cast; ring
    refine withDensity_map_natBranch renyiMap MS IS h₅ g₅ measurable_renyiMap hh₅_meas hh₅_nn
      hIS.1 hIS.2.1 hIS.2.2.1 hIS.2.2.2 ?_ ?_ ?_ ?_
    · intro m x hx
      rw [hMS_eval]
      have hd : (0 : ℝ) < (m : ℝ) + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have hd1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hd2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      refine ⟨⟨?_, ?_⟩, ((example_5_pointwise ha).2.2 (le_of_lt hx.1) hx.2).1 m⟩
      · dsimp only [fS]
        rw [div_lt_div_iff₀ hd1 hd]
        push_cast
        nlinarith [hx.1]
      · dsimp only [fS]
        rw [div_lt_div_iff₀ hd hd2]
        push_cast
        nlinarith [hx.2]
    · intro m y hy
      have hy1 : y < 1 := (hIS.2.1 m hy).2
      have hflt : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < y := hy.1
      have hfgt : y < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := hy.2
      have hd : 0 < 1 - y := sub_pos.mpr hy1
      refine ⟨y / (1 - y) - (m : ℝ), ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, lt_div_iff₀ hd]
        have h1 : (m : ℝ) < y * ((m + 1 : ℕ) : ℝ) := (div_lt_iff₀ (by positivity)).mp hflt
        push_cast at h1
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
        have h2 : y * ((m + 2 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) :=
          (lt_div_iff₀ (by positivity)).mp hfgt
        push_cast at h2
        linarith
      · rw [hMS_eval]
        have hm1 : (m : ℝ) + (y / (1 - y) - (m : ℝ)) = y / (1 - y) := by ring
        have hm2 : (m : ℝ) + 1 + (y / (1 - y) - (m : ℝ)) = 1 / (1 - y) := by
          field_simp [ne_of_gt hd]; ring
        rw [hm1, hm2, div_div_div_cancel_right₀ (ne_of_gt hd), div_one]
    · intro m x hx
      simp only [MS, Matrix.of_apply]
      push_cast; linarith [hx.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · intro x hx
      simp_rw [hMS_eval, hMS_jac]
      dsimp only [g₅]
      have hd := example_5_density_Z ha hx.1
      dsimp only at hd
      rw [← hd.2]
      refine Summable.hasSum ?_
      refine hd.1.congr fun m ↦ ?_
      dsimp only [h₅]
      have hm0 : (0 : ℝ) ≤ (a : ℝ) * (m : ℝ) := by positivity
      have h1 : (m : ℝ) + 1 + x ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have h2 : (a : ℝ) * (m : ℝ) + (a : ℝ) - 1 + (a : ℝ) * x ≠ 0 := by
        have : 0 ≤ (a : ℝ) * x := mul_nonneg (le_of_lt ha_pos) (le_of_lt hx.1)
        linarith
      have hden : (a : ℝ) - 1 + ((m : ℝ) + x) / ((m : ℝ) + 1 + x) =
          (((a : ℝ) - 1) * ((m : ℝ) + 1 + x) + ((m : ℝ) + x)) / ((m : ℝ) + 1 + x) :=
        add_div' _ _ _ h1
      have hnum : ((a : ℝ) - 1) * ((m : ℝ) + 1 + x) + ((m : ℝ) + x) ≠ 0 := by
        have : 0 ≤ ((a : ℝ) - 1) * ((m : ℝ) + 1 + x) :=
          mul_nonneg (by linarith) (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      rw [hden, one_div_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero hnum (pow_ne_zero 2 h1))]
      ring
  have hU_mp : MeasurePreserving (aAdicMap a ∘ renyiMap) μU μU := by
    let MU : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (n : ℝ) + (a : ℝ) | 0, 1 => 1 | 1, 0 => (n : ℝ) | 1, 1 => 1
    let fU : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n + a : ℕ) : ℝ)
    let IU : ℕ → Set ℝ := fun n ↦ Ioo (fU n) (fU (n + 1))
    have hfU_mono : Monotone fU := by
      intro i j hij
      dsimp only [fU]
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < i + a))
        (by exact_mod_cast (by omega : 0 < j + a))]
      push_cast
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    have hfU_lim : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, y ≤ fU n := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy.2) ha_pos)
      refine ⟨n + 1, ?_⟩
      dsimp only [fU]
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n + 1 + a))]
      have hn_cast : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < (1 - y) / (a : ℝ) := by
        push_cast; exact hn
      have hn' : 1 < (((n + 1 : ℕ) : ℝ) * ((1 - y) / (a : ℝ))) :=
        (div_lt_iff₀' (by positivity)).mp hn_cast
      have hn'' : (a : ℝ) < ((n + 1 : ℕ) : ℝ) * (1 - y) := by
        have hmul := mul_lt_mul_of_pos_left hn' ha_pos
        field_simp [ne_of_gt ha_pos] at hmul
        linarith
      push_cast at hn'' ⊢
      nlinarith [hy.2, ha_pos]
    have hIU := iUnion_Ioo_monotone_props fU (by simp [fU]) hfU_mono
      (fun k ↦ div_le_one_of_le₀ (by push_cast; linarith) (by positivity)) hfU_lim
    have hMU_eval : ∀ n x, mobiusEval (MU n) x = ((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x) := by
      intro n x
      simp only [mobiusEval_def, MU, Matrix.of_apply]
      ring
    have hMU_jac : ∀ n x, mobiusJacobian (MU n) x = (a : ℝ) / ((n : ℝ) + (a : ℝ) + x) ^ 2 := by
      intro n x
      simp only [mobiusJacobian_def, MU, Matrix.det_fin_two, Matrix.of_apply]
      have hdet : ((n : ℝ) + (a : ℝ)) * 1 - 1 * (n : ℝ) = (a : ℝ) := by ring
      rw [hdet, abs_of_pos ha_pos, one_mul]
    refine measurePreserving_of_kuzmin_natBranch (aAdicMap a ∘ renyiMap) MU IU h₅
      ((measurable_aAdicMap a).comp measurable_renyiMap) hh₅_meas hh₅_nn
      hIU.1 hIU.2.1 hIU.2.2.1 hIU.2.2.2 ?_ ?_ ?_ ?_
    · intro n x hx
      rw [hMU_eval, Function.comp_apply]
      have hd : (0 : ℝ) < (n : ℝ) + (a : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hd1 : (0 : ℝ) < ((n + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + a)
      have hd2 : (0 : ℝ) < ((n + 1 + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 + a)
      refine ⟨⟨?_, ?_⟩, ((example_5_pointwise ha).2.2 (le_of_lt hx.1) hx.2).2 n⟩
      · dsimp only [fU]
        rw [div_lt_div_iff₀ hd1 hd]
        push_cast
        nlinarith [hx.1]
      · dsimp only [fU]
        rw [div_lt_div_iff₀ hd hd2]
        push_cast
        nlinarith [hx.2]
    · intro n y hy
      have hy1 : y < 1 := (hIU.2.1 n hy).2
      have hflt : (n : ℝ) / ((n + a : ℕ) : ℝ) < y := hy.1
      have hfgt : y < ((n + 1 : ℕ) : ℝ) / ((n + 1 + a : ℕ) : ℝ) := hy.2
      have hd : 0 < 1 - y := sub_pos.mpr hy1
      refine ⟨(a : ℝ) * y / (1 - y) - (n : ℝ), ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, lt_div_iff₀ hd]
        have h1 : (n : ℝ) < y * ((n + a : ℕ) : ℝ) :=
          (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n + a))).mp hflt
        push_cast at h1
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
        have h2 : y * ((n + 1 + a : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) :=
          (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < n + 1 + a))).mp hfgt
        push_cast at h2
        linarith
      · rw [hMU_eval]
        have hn1 : (n : ℝ) + ((a : ℝ) * y / (1 - y) - (n : ℝ)) = (a : ℝ) * y / (1 - y) := by ring
        have hn2 : (n : ℝ) + (a : ℝ) + ((a : ℝ) * y / (1 - y) - (n : ℝ)) = (a : ℝ) / (1 - y) := by
          field_simp [ne_of_gt hd]; ring
        rw [hn1, hn2, div_div_div_cancel_right₀ (ne_of_gt hd),
          mul_div_cancel_left₀ _ (ne_of_gt ha_pos)]
    · intro n x hx
      simp only [MU, Matrix.of_apply]
      linarith [hx.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro x hx
      simp_rw [hMU_eval, hMU_jac]
      have hterm : (fun n : ℕ ↦ h₅ (((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x)) *
          ((a : ℝ) / ((n : ℝ) + (a : ℝ) + x) ^ 2)) =
          fun n : ℕ ↦ 1 / (((a : ℝ) - 1 + x) + (n : ℝ) * 1) -
            1 / (((a : ℝ) - 1 + x) + ((n + 1 : ℕ) : ℝ) * 1) := by
        ext n
        dsimp only [h₅]
        have hd1 : (n : ℝ) + (a : ℝ) + x ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        have hd2 : ((a : ℝ) - 1 + x) + (n : ℝ) * 1 ≠ 0 := by
          linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        have hd3 : ((a : ℝ) - 1 + x) + ((n + 1 : ℕ) : ℝ) * 1 ≠ 0 := by
          push_cast; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        have hden : (a : ℝ) - 1 + ((n : ℝ) + x) / ((n : ℝ) + (a : ℝ) + x) =
            (((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) + ((n : ℝ) + x)) /
              ((n : ℝ) + (a : ℝ) + x) :=
          add_div' _ _ _ hd1
        have hnum : ((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) + ((n : ℝ) + x) ≠ 0 := by
          have : 0 ≤ ((a : ℝ) - 1) * ((n : ℝ) + (a : ℝ) + x) :=
            mul_nonneg (by linarith) (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
          linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        rw [hden, one_div_div, div_mul_div_comm, div_sub_div _ _ hd2 hd3,
          div_eq_div_iff (mul_ne_zero hnum (pow_ne_zero 2 hd1)) (mul_ne_zero hd2 hd3)]
        push_cast; ring
      rw [hterm]
      simpa [h₅] using hasSum_recip_arith_prog (by linarith [hx.1] : 0 < (a : ℝ) - 1 + x)
        zero_lt_one
  have hZ_mp : MeasurePreserving (renyiMap ∘ aAdicMap a) μZ μZ := by
    rw [← hmap_eq]
    exact theorem_4_pushforward (measurable_renyiMap.comp (measurable_aAdicMap a))
      measurable_renyiMap rfl hU_mp
  exact ⟨hμU_pf, hμZ_pf, hmap_eq, hU_mp, hZ_mp⟩

end Example5

end Papers.arxiv_2602_19744
