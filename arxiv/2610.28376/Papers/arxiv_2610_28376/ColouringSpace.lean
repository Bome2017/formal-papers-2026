module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2610_28376.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The Metric Space $\mathcal{M}$ of Measurable Three-Colourings

This module constructs the weighted local-disagreement pseudometric $d(f, g)$ and the quotient
metric space $\mathcal{M}$ (`ColouringSpace`) of almost-everywhere equivalence classes of Lebesgue
measurable three-colourings $f : \mathbb{R} \to \{R, G, B\}$, proves the comparison inequalities
between $d_{\mathcal{M}}$, $d_{\mathbb{R}}$, and $d_I$, and establishes completeness of
$\mathcal{M}$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».distLevel`, `Papers.«arxiv-2610.28376».colouringDist`: normalized
  level-$n$ distance $d^{(n)}(f, g)$ and weighted distance $d(f, g)$.
- `Papers.«arxiv-2610.28376».ColouringSpace`: the metric space $\mathcal{M}$ of almost-everywhere
  equivalence classes of Lebesgue measurable three-colourings.
- `Papers.«arxiv-2610.28376».ColouringSpace.ofReal_dist_le_distReal`:
  $d_{\mathcal{M}}(f, g) \le d_{\mathbb{R}}(f, g)$.
- `Papers.«arxiv-2610.28376».ColouringSpace.distSet_le_four_mul_dist`:
  $d_I(f, g) \le 4\, d_{\mathcal{M}}(f, g)$ for $I \subseteq [-1, 1]$.
- `Papers.«arxiv-2610.28376».completeSpace_colouringSpace`: completeness of $\mathcal{M}$.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Section 2 (`sec:setup`,
  `lem:M-complete`, `eq:dI-leq-4dm`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Normalized level-$n$ distance $d^{(n)}(f, g) := \frac{1}{2n} d_{[-n, n]}(f, g)$ for $n \ge 1$
(and $0$ at $n = 0$). -/
noncomputable def distLevel (n : ℕ) (f g : ℝ → Colour) : ℝ :=
  if n = 0 then 0 else (1 / (2 * (n : ℝ))) * (distSet (Icc (-(n : ℝ)) (n : ℝ)) f g).toReal

theorem distLevel_def (n : ℕ) (f g : ℝ → Colour) :
    distLevel n f g =
      if n = 0 then 0
      else (1 / (2 * (n : ℝ))) * (distSet (Icc (-(n : ℝ)) (n : ℝ)) f g).toReal := by
  rfl

@[simp]
theorem distLevel_zero (f g : ℝ → Colour) : distLevel 0 f g = 0 := by
  simp [distLevel]

theorem distLevel_succ (n : ℕ) (f g : ℝ → Colour) :
    distLevel (n + 1) f g =
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) *
        (distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g).toReal := by
  simp [distLevel]

theorem distLevel_nonneg (n : ℕ) (f g : ℝ → Colour) : 0 ≤ distLevel n f g := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [distLevel, hn, ↓reduceIte]
    positivity

theorem distLevel_le_one (n : ℕ) (f g : ℝ → Colour) : distLevel n f g ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [distLevel, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hv : distSet (Icc (-(n : ℝ)) (n : ℝ)) f g ≤ volume (Icc (-(n : ℝ)) (n : ℝ)) :=
      distSet_le_volume _ f g
    have htr : (distSet (Icc (-(n : ℝ)) (n : ℝ)) f g).toReal ≤ 2 * (n : ℝ) := by
      have h1 := ENNReal.toReal_mono measure_Icc_lt_top.ne hv
      have h2 : (volume (Icc (-(n : ℝ)) (n : ℝ))).toReal = 2 * (n : ℝ) := by
        change volume.real (Icc (-(n : ℝ)) (n : ℝ)) = 2 * (n : ℝ)
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      exact h1.trans_eq h2
    calc (1 / (2 * (n : ℝ))) * (distSet (Icc (-(n : ℝ)) (n : ℝ)) f g).toReal
        ≤ (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) := by gcongr
      _ = 1 := one_div_mul_cancel (by positivity)

theorem distLevel_self (n : ℕ) (f : ℝ → Colour) : distLevel n f f = 0 := by
  simp [distLevel]

theorem distLevel_comm (n : ℕ) (f g : ℝ → Colour) : distLevel n f g = distLevel n g f := by
  simp only [distLevel, distSet_comm]

theorem distLevel_triangle (n : ℕ) (f g h : ℝ → Colour) :
    distLevel n f h ≤ distLevel n f g + distLevel n g h := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [distLevel, hn, ↓reduceIte, ← mul_add]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfin1 : distSet (Icc (-(n : ℝ)) (n : ℝ)) f h ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ f h)
    have hfin2 : distSet (Icc (-(n : ℝ)) (n : ℝ)) f g ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ f g)
    have hfin3 : distSet (Icc (-(n : ℝ)) (n : ℝ)) g h ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ g h)
    have htri := (ENNReal.toReal_le_toReal hfin1 (ENNReal.add_ne_top.mpr ⟨hfin2, hfin3⟩)).mpr
      (distSet_triangle _ f g h)
    rw [ENNReal.toReal_add hfin2 hfin3] at htri
    gcongr

theorem distLevel_congr_ae (n : ℕ) {f₁ f₂ g₁ g₂ : ℝ → Colour}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    distLevel n f₁ g₁ = distLevel n f₂ g₂ := by
  simp only [distLevel, distSet_congr_ae _ hf hg]

/-- Weighted colouring pseudometric
$d(f, g) := \sum_{n=1}^{\infty} \frac{d^{(n)}(f, g)}{2^n}$. -/
noncomputable def colouringDist (f g : ℝ → Colour) : ℝ :=
  ∑' n : ℕ, distLevel (n + 1) f g / (2 : ℝ) ^ (n + 1)

theorem colouringDist_def (f g : ℝ → Colour) :
    colouringDist f g = ∑' n : ℕ, distLevel (n + 1) f g / (2 : ℝ) ^ (n + 1) := by
  rfl

private lemma summable_colouringDist_term (f g : ℝ → Colour) :
    Summable (fun n : ℕ ↦ distLevel (n + 1) f g / (2 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity [distLevel_nonneg (n + 1) f g])
    (fun n ↦ ?_) hgeom
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right (distLevel_le_one (n + 1) f g) (by positivity)

theorem colouringDist_nonneg (f g : ℝ → Colour) : 0 ≤ colouringDist f g :=
  tsum_nonneg fun n ↦ div_nonneg (distLevel_nonneg (n + 1) f g) (by positivity)

@[simp]
theorem colouringDist_self (f : ℝ → Colour) : colouringDist f f = 0 := by
  simp [colouringDist, distLevel_self]

theorem colouringDist_comm (f g : ℝ → Colour) : colouringDist f g = colouringDist g f := by
  simp only [colouringDist, distLevel_comm]

theorem colouringDist_triangle (f g h : ℝ → Colour) :
    colouringDist f h ≤ colouringDist f g + colouringDist g h := by
  rw [colouringDist, colouringDist, colouringDist,
    ← (summable_colouringDist_term f g).tsum_add (summable_colouringDist_term g h)]
  refine (summable_colouringDist_term f h).tsum_le_tsum (fun n ↦ ?_)
    ((summable_colouringDist_term f g).add (summable_colouringDist_term g h))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (distLevel_triangle (n + 1) f g h) (by positivity)

theorem colouringDist_congr_ae {f₁ f₂ g₁ g₂ : ℝ → Colour}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    colouringDist f₁ g₁ = colouringDist f₂ g₂ := by
  simp only [colouringDist, distLevel_congr_ae _ hf hg]

/-- Coordinate bound recovering $d_{[-N, N]}(f, g)$ from $d(f, g)$ for every $N \ge 1$. -/
theorem distSet_Icc_le_mul_colouringDist {N : ℕ} (hN : 1 ≤ N) (f g : ℝ → Colour) :
    (distSet (Icc (-(N : ℝ)) (N : ℝ)) f g).toReal ≤
      (2 * (N : ℝ) * (2 : ℝ) ^ N) * colouringDist f g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hle : distLevel (k + 1) f g / (2 : ℝ) ^ (k + 1) ≤ colouringDist f g :=
    (summable_colouringDist_term f g).le_tsum k fun m _ ↦
      div_nonneg (distLevel_nonneg (m + 1) f g) (by positivity)
  rw [distLevel_succ] at hle
  have hk_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  calc (distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) f g).toReal
      = (2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) *
          ((1 / (2 * ((k + 1 : ℕ) : ℝ))) *
            (distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) f g).toReal /
            (2 : ℝ) ^ (k + 1)) := by field_simp
    _ ≤ (2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) * colouringDist f g := by gcongr

/-- Vanishing of $d(f, g)$ is equivalent to almost-everywhere equality $f =^{\mathrm{a.e.}} g$. -/
theorem colouringDist_eq_zero_iff_ae_eq {f g : ℝ → Colour} :
    colouringDist f f = 0 ∧ (colouringDist f g = 0 ↔ f =ᵐ[volume] g) := by
  refine ⟨colouringDist_self f, ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩⟩
  · have hall : ∀ n : ℕ, distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g = 0 := by
      intro n
      have htr : (distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g).toReal ≤ 0 := by
        have := distSet_Icc_le_mul_colouringDist (Nat.succ_le_succ (Nat.zero_le n)) f g
        simpa [h0] using this
      have hfin : distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ f g)
      exact ((ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm htr ENNReal.toReal_nonneg)).resolve_right hfin
    have hunion : {x : ℝ | f x ≠ g x} =
        ⋃ n : ℕ, {x ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) | f x ≠ g x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_Icc]
      refine ⟨fun hne ↦ ?_, fun ⟨_, _, hne⟩ ↦ hne⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine ⟨n, ⟨?_, ?_⟩, hne⟩
      · linarith [neg_abs_le x,
          show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n]
      · linarith [le_abs_self x,
          show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n]
    rw [EventuallyEq, eventually_iff_exists_mem]
    refine ⟨{x : ℝ | f x = g x}, ?_, fun _ hx ↦ hx⟩
    rw [mem_ae_iff]
    have hcompl : {x : ℝ | f x = g x}ᶜ = {x : ℝ | f x ≠ g x} := by ext x; simp
    rw [hcompl, hunion]
    exact measure_iUnion_null fun n ↦ distSet_def _ f g ▸ hall n
  · rw [colouringDist_congr_ae hae EventuallyEq.rfl, colouringDist_self]

/-! ### The metric space $\mathcal{M}$ (`ColouringSpace`) -/

/-- The metric space $\mathcal{M}$ of equivalence classes of Lebesgue measurable three-colourings
$f : \mathbb{R} \to \{R, G, B\}$ modulo null sets, equipped with the distance $d_{\mathcal{M}}$. -/
@[ext]
structure ColouringSpace : Type where
  /-- Construct an element of $\mathcal{M}$ from an almost-everywhere equivalence class. -/
  ofAEEqFun ::
  /-- Underlying `AEEqFun` class in $\mathbb{R} \to_{\mathrm{m}}[\lambda] \{R, G, B\}$. -/
  toAEEqFun : ℝ →ₘ[volume] Colour

namespace ColouringSpace

/-- Canonical equivalence between `ColouringSpace` and `ℝ →ₘ[volume] Colour`. -/
def equivAEEqFun : ColouringSpace ≃ (ℝ →ₘ[volume] Colour) where
  toFun := toAEEqFun
  invFun := ofAEEqFun
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivAEEqFun_apply (f : ColouringSpace) : equivAEEqFun f = f.toAEEqFun := by
  rfl

@[simp]
theorem equivAEEqFun_symm_apply (f : ℝ →ₘ[volume] Colour) :
    equivAEEqFun.symm f = ofAEEqFun f := by
  rfl

/-- Representative function coercion `ColouringSpace → (ℝ → Colour)` via `AEEqFun`. -/
noncomputable instance instCoeFun : CoeFun ColouringSpace (fun _ ↦ ℝ → Colour) where
  coe f := ⇑f.toAEEqFun

/-- Every element of `ColouringSpace` has a Borel measurable representative. -/
theorem measurable_coe (f : ColouringSpace) : Measurable (f : ℝ → Colour) :=
  f.toAEEqFun.measurable

/-- Every element of `ColouringSpace` has a Lebesgue measurable representative. -/
theorem nullMeasurable_coe (f : ColouringSpace) : NullMeasurable (f : ℝ → Colour) volume :=
  f.measurable_coe.nullMeasurable

/-- Equivalence-class constructor sending a Lebesgue measurable colouring
$f : \mathbb{R} \to \{R, G, B\}$ to its class in $\mathcal{M}$. -/
noncomputable def mk (f : ℝ → Colour) (hf : NullMeasurable f volume) : ColouringSpace :=
  ofAEEqFun (AEEqFun.mk f hf.aemeasurable.aestronglyMeasurable)

theorem mk_def (f : ℝ → Colour) (hf : NullMeasurable f volume) :
    mk f hf = ofAEEqFun (AEEqFun.mk f hf.aemeasurable.aestronglyMeasurable) := by
  rfl

/-- Coercing `mk f hf` agrees almost everywhere with $f$. -/
theorem coeFn_mk (f : ℝ → Colour) (hf : NullMeasurable f volume) :
    (mk f hf : ℝ → Colour) =ᵐ[volume] f :=
  AEEqFun.coeFn_mk f hf.aemeasurable.aestronglyMeasurable

@[simp]
theorem mk_eq_mk {f g : ℝ → Colour} {hf : NullMeasurable f volume} {hg : NullMeasurable g volume} :
    mk f hf = mk g hg ↔ f =ᵐ[volume] g := by
  rw [ColouringSpace.ext_iff, mk, mk, AEEqFun.mk_eq_mk]

@[simp]
theorem mk_coe (f : ColouringSpace) : mk f f.nullMeasurable_coe = f := by
  ext1
  exact AEEqFun.mk_coeFn f.toAEEqFun

/-- Inhabited instance on `ColouringSpace` via the constant-$R$ colouring. -/
noncomputable instance instInhabited : Inhabited ColouringSpace :=
  ⟨mk (fun _ ↦ .R) measurable_const.nullMeasurable⟩

/-- Metric space structure $d_{\mathcal{M}}$ on $\mathcal{M}$. -/
noncomputable instance instMetricSpace : MetricSpace ColouringSpace where
  dist f g := colouringDist f g
  dist_self f := colouringDist_self f
  dist_comm f g := colouringDist_comm f g
  dist_triangle f g h := colouringDist_triangle f g h
  eq_of_dist_eq_zero {f g} h0 := by
    ext1
    exact AEEqFun.ext ((colouringDist_eq_zero_iff_ae_eq.2).mp h0)

theorem dist_eq (f g : ColouringSpace) : dist f g = colouringDist f g := by
  rfl

@[simp]
theorem dist_mk_mk {f g : ℝ → Colour} (hf : NullMeasurable f volume)
    (hg : NullMeasurable g volume) :
    dist (mk f hf) (mk g hg) = colouringDist f g :=
  colouringDist_congr_ae (coeFn_mk f hf) (coeFn_mk g hg)

/-- Predicate that a colouring class in $\mathcal{M}$ has an abelian square. -/
def HasAbelianSquare (f : ColouringSpace) : Prop :=
  ∃ U : Set ℝ, IsAbelianSquare f U

theorem hasAbelianSquare_def (f : ColouringSpace) :
    f.HasAbelianSquare ↔ ∃ U : Set ℝ, IsAbelianSquare f U := by
  rfl

@[simp]
theorem hasAbelianSquare_mk_iff {f : ℝ → Colour} (hf : NullMeasurable f volume) :
    (mk f hf).HasAbelianSquare ↔ ∃ U : Set ℝ, IsAbelianSquare f U :=
  exists_congr fun U ↦ isAbelianSquare_congr_ae (coeFn_mk f hf) U

/-- Predicate that a colouring class in $\mathcal{M}$ avoids abelian squares. -/
def AvoidsAbelianSquares (f : ColouringSpace) : Prop :=
  Papers.arxiv_2610_28376.AvoidsAbelianSquares f

theorem avoidsAbelianSquares_def (f : ColouringSpace) :
    f.AvoidsAbelianSquares ↔ Papers.arxiv_2610_28376.AvoidsAbelianSquares f := by
  rfl

theorem avoidsAbelianSquares_iff_not_hasAbelianSquare (f : ColouringSpace) :
    f.AvoidsAbelianSquares ↔ ¬ f.HasAbelianSquare := by
  simp [AvoidsAbelianSquares, HasAbelianSquare,
    Papers.arxiv_2610_28376.avoidsAbelianSquares_def]

@[simp]
theorem avoidsAbelianSquares_mk_iff {f : ℝ → Colour} (hf : NullMeasurable f volume) :
    (mk f hf).AvoidsAbelianSquares ↔ Papers.arxiv_2610_28376.AvoidsAbelianSquares f :=
  avoidsAbelianSquares_congr_ae (coeFn_mk f hf)

end ColouringSpace

/-! ### Comparison estimates between $d_{\mathcal{M}}$, $d_{\mathbb{R}}$, and $d_I$, and
completeness of $\mathcal{M}$ -/

/-- Global domination $d_{\mathcal{M}}(f, g) \le d_{\mathbb{R}}(f, g)$ in $[0, \infty]$. -/
theorem ofReal_colouringDist_le_distReal (f g : ℝ → Colour) :
    ENNReal.ofReal (colouringDist f g) ≤ distReal f g := by
  by_cases htop : distReal f g = ⊤
  · simp [htop]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    have hsum1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      have h := tsum_geometric_two
      have hshift := (summable_geometric_two).tsum_eq_zero_add
      simp only [pow_zero] at hshift
      have heq : (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
        ext n; simp [one_div]
      linarith [h, hshift, congrArg tsum heq]
    have hterm : ∀ n : ℕ, distLevel (n + 1) f g ≤ (distReal f g).toReal := fun n ↦ by
      rw [distLevel_succ]
      have h1 : (distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g).toReal ≤
          (distReal f g).toReal :=
        ENNReal.toReal_mono htop (distSet_le_distReal _ f g)
      have hcoeff : 1 / (2 * ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        linarith
      calc (1 / (2 * ((n + 1 : ℕ) : ℝ))) *
            (distSet (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) f g).toReal
          ≤ 1 * (distReal f g).toReal :=
            mul_le_mul hcoeff h1 ENNReal.toReal_nonneg zero_le_one
        _ = (distReal f g).toReal := one_mul _
    have hgeom : Summable (fun n : ℕ ↦ (distReal f g).toReal * (1 / 2 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_two).comp_injective Nat.succ_injective).mul_left _
    calc colouringDist f g
        ≤ ∑' n : ℕ, (distReal f g).toReal * (1 / 2 : ℝ) ^ (n + 1) := by
          refine (summable_colouringDist_term f g).tsum_le_tsum (fun n ↦ ?_) hgeom
          rw [one_div_pow, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hterm n) (by positivity)
      _ = (distReal f g).toReal * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
      _ = (distReal f g).toReal := by rw [hsum1, mul_one]

/-- Metric-space version of $d_{\mathcal{M}}(f, g) \le d_{\mathbb{R}}(f, g)$. -/
theorem ColouringSpace.ofReal_dist_le_distReal (f g : ColouringSpace) :
    ENNReal.ofReal (dist f g) ≤ distReal f g :=
  ofReal_colouringDist_le_distReal f g

/-- Local comparison $d_I(f, g) \le 4\, d_{\mathcal{M}}(f, g)$ for every subset
$I \subseteq [-1, 1]$. -/
theorem distSet_le_four_mul_colouringDist {I : Set ℝ} (hI : I ⊆ Icc (-1 : ℝ) 1)
    (f g : ℝ → Colour) :
    (distSet I f g).toReal ≤ 4 * colouringDist f g := by
  have hfin1 : distSet (Icc (-1 : ℝ) 1) f g ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ f g)
  have hmono : (distSet I f g).toReal ≤ (distSet (Icc (-1 : ℝ) 1) f g).toReal :=
    ENNReal.toReal_mono hfin1 (distSet_mono hI f g)
  have hN1 := distSet_Icc_le_mul_colouringDist (le_rfl : 1 ≤ 1) f g
  norm_num at hN1
  exact hmono.trans hN1

/-- Metric-space version of $d_I(f, g) \le 4\, d_{\mathcal{M}}(f, g)$ for $I \subseteq [-1, 1]$. -/
theorem ColouringSpace.distSet_le_four_mul_dist {I : Set ℝ} (hI : I ⊆ Icc (-1 : ℝ) 1)
    (f g : ColouringSpace) :
    (distSet I f g).toReal ≤ 4 * dist f g :=
  distSet_le_four_mul_colouringDist hI f g

/-- Tail estimate in $\mathcal{M}$: if a sequence $(u_k)$ converges to $u$ in $\mathcal{M}$ and
$d_{\mathbb{R}}(u_k, u_m) \le \Delta$ for all $m \ge k$, then
$d_{\mathbb{R}}(u_k, u) \le \Delta$. -/
theorem ColouringSpace.distReal_le_of_tendsto {u : ℕ → ColouringSpace} {lim : ColouringSpace}
    (htend : Tendsto u atTop (𝓝 lim)) {k : ℕ} {Δ : ℝ}
    (htail : ∀ m ≥ k, distReal (u k) (u m) ≤ ENNReal.ofReal Δ) :
    distReal (u k) lim ≤ ENNReal.ofReal Δ := by
  let S : ℕ → Set ℝ := fun N ↦
    {x ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) |
      (u k : ℝ → Colour) x ≠ (lim : ℝ → Colour) x}
  have hbounded : ∀ N : ℕ, volume (S N) ≤ ENNReal.ofReal Δ := by
    intro N
    set sN := Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)
    rw [show volume (S N) = distSet sN (u k) lim by simp [S, sN, distSet_def]]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    by_cases hη_top : η = ⊤
    · simp [hη_top]
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    set C : ℝ := 2 * ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N + 1)
    have hC_pos : 0 < C := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend (η.toReal / C) (div_pos hη_pos hC_pos)
    let m := max k M
    have hmk : k ≤ m := le_max_left k M
    have hmM : M ≤ m := le_max_right k M
    have hd_km : distSet sN (u k) (u m) ≤ ENNReal.ofReal Δ :=
      (distSet_le_distReal sN (u k) (u m)).trans (htail m hmk)
    have hd_ml_real : (distSet sN (u m) lim).toReal ≤ η.toReal := by
      calc (distSet sN (u m) lim).toReal
          ≤ C * dist (u m) lim :=
            distSet_Icc_le_mul_colouringDist (Nat.succ_le_succ (Nat.zero_le N)) (u m) lim
        _ ≤ C * (η.toReal / C) := by gcongr; exact (hM m hmM).le
        _ = η.toReal := mul_div_cancel₀ _ hC_pos.ne'
    have hfin_sN : distSet sN (u m) lim ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume sN (u m) lim)
    have hd_ml : distSet sN (u m) lim ≤ η := by
      rw [← ENNReal.ofReal_toReal hfin_sN, ← ENNReal.ofReal_toReal hη_top]
      exact ENNReal.ofReal_le_ofReal hd_ml_real
    exact (distSet_triangle sN (u k) (u m) lim).trans (add_le_add hd_km hd_ml)
  have hunion : {x : ℝ | (u k : ℝ → Colour) x ≠ (lim : ℝ → Colour) x} = ⋃ N : ℕ, S N := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_Icc]
    refine ⟨fun hne ↦ ?_, fun ⟨_, _, hne⟩ ↦ hne⟩
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine ⟨N, ⟨?_, ?_⟩, hne⟩
    · linarith [neg_abs_le x,
        show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
    · linarith [le_abs_self x,
        show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
  have hmono : Monotone S := by
    intro a b hab x ⟨hxIcc, hne⟩
    have habR : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hab
    exact ⟨⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩, hne⟩
  rw [distReal_def, hunion]
  exact le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hmono) tendsto_const_nhds hbounded

private lemma tendsto_finset_sum_zero {M : ℕ} {F : ℕ → ℕ → ℝ}
    (hF : ∀ n : ℕ, Tendsto (F n) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.range M, F n k) atTop (𝓝 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using ih.add (hF M)

/-- The metric space $\mathcal{M}$ of equivalence classes of measurable three-colourings is
complete. -/
theorem completeSpace_colouringSpace : CompleteSpace ColouringSpace := by
  let B : ℕ → ℝ := fun k ↦ 1 / ((2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ k)
  have hB_pos : ∀ k : ℕ, 0 < B k := fun k ↦ by positivity
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun u hu ↦ ?_
  have hstep : ∀ k : ℕ,
      distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) (u k) (u (k + 1)) ≤
        (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hdist_lt : dist (u k) (u (k + 1)) < B k := hu k k (k + 1) le_rfl (Nat.le_succ k)
    have htr := distSet_Icc_le_mul_colouringDist (Nat.succ_le_succ (Nat.zero_le k))
      (u k) (u (k + 1))
    have hC_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by positivity
    have hle : (distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) (u k) (u (k + 1))).toReal ≤
        (1 / 2 : ℝ) ^ k := by
      calc (distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) (u k) (u (k + 1))).toReal
          ≤ (2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) * B k :=
            htr.trans (mul_le_mul_of_nonneg_left hdist_lt.le hC_pos.le)
        _ = (1 / 2 : ℝ) ^ k := by
            simp only [B, one_div_pow]
            field_simp
    have hfin : distSet (Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) (u k) (u (k + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ _ _)
    rw [← ENNReal.ofReal_toReal hfin]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, ← one_div]
  have hae_stationary :
      ∀ᵐ x : ℝ ∂volume, ∃ c : Colour, ∀ᶠ k in atTop, (u k : ℝ → Colour) x = c := by
    have hae_each : ∀ N : ℕ, ∀ᵐ x : ℝ ∂volume,
        x ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) →
          ∃ c : Colour, ∀ᶠ k in atTop, (u k : ℝ → Colour) x = c := by
      intro N
      set sN := Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)
      let E : ℕ → Set ℝ := fun k ↦ {x ∈ sN | (u k : ℝ → Colour) x ≠ (u (k + 1) : ℝ → Colour) x}
      have hsum_fin : (∑' k : ℕ, volume (E (k + N))) ≠ ⊤ := by
        have hle_geom : ∑' k : ℕ, volume (E (k + N)) ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [show volume (E (k + N)) = distSet sN (u (k + N)) (u (k + N + 1)) by
            simp [E, distSet_def]]
          have hsub : sN ⊆ Icc (-((k + N + 1 : ℕ) : ℝ)) ((k + N + 1 : ℕ) : ℝ) := by
            intro x hx
            have hNR : ((N + 1 : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hpow : (1 / 2 : ℝ≥0∞) ^ (k + N) ≤ (1 / 2 : ℝ≥0∞) ^ k :=
            pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_add_right k N)
          exact ((distSet_mono hsub (u (k + N)) (u (k + N + 1))).trans (hstep (k + N))).trans hpow
        refine ne_top_of_le_ne_top ?_ hle_geom
        rw [ENNReal.tsum_geometric]
        norm_num
      filter_upwards [ae_eventually_notMem hsum_fin] with x hx hxN
      rw [eventually_atTop] at hx
      obtain ⟨K, hK⟩ := hx
      refine ⟨(u (K + N) : ℝ → Colour) x, eventually_atTop.mpr ⟨K + N, fun m hm ↦ ?_⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => rfl
      | succ d ih =>
        have hnot : x ∉ E (K + d + N) := hK (K + d) (Nat.le_add_right K d)
        have heq_step : (u (K + N + d) : ℝ → Colour) x = (u (K + N + d + 1) : ℝ → Colour) x := by
          by_contra hne
          apply hnot
          have hidx : K + d + N = K + N + d := by omega
          rw [hidx]
          exact ⟨hxN, hne⟩
        exact heq_step.symm.trans ih
    rw [← ae_all_iff] at hae_each
    filter_upwards [hae_each] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    apply hx N
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le x,
        show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
    · linarith [le_abs_self x,
        show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
  classical
  let g : ℝ → Colour := fun x ↦
    if h : ∃ c : Colour, ∀ᶠ k in atTop, (u k : ℝ → Colour) x = c then h.choose else .R
  have hae_tendsto :
      ∀ᵐ x : ℝ ∂volume, Tendsto (fun k ↦ (u k : ℝ → Colour) x) atTop (𝓝 (g x)) := by
    filter_upwards [hae_stationary] with x hx
    have hg : g x = hx.choose := dite_eq_left_of_eq_true (eq_true hx)
    rw [hg, tendsto_atTop_nhds]
    intro U hU _
    obtain ⟨K, hK⟩ := eventually_atTop.mp hx.choose_spec
    exact ⟨K, fun k hk ↦ (hK k hk) ▸ hU⟩
  have hg_aemeas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (u k).toAEEqFun.aestronglyMeasurable)
      hae_tendsto
  let lim : ColouringSpace := ColouringSpace.ofAEEqFun (AEEqFun.mk g hg_aemeas)
  have hlim_ae : (lim : ℝ → Colour) =ᵐ[volume] g := AEEqFun.coeFn_mk g hg_aemeas
  have hae_eq_ev : ∀ᵐ x : ℝ ∂volume,
      ∀ᶠ k in atTop, (u k : ℝ → Colour) x = (lim : ℝ → Colour) x := by
    filter_upwards [hae_stationary, hlim_ae] with x hx hlimx
    have hg : g x = hx.choose := dite_eq_left_of_eq_true (eq_true hx)
    filter_upwards [hx.choose_spec] with k hk
    rw [hk, ← hg, hlimx]
  refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + M + 1) < ε / 2 := by
    have htail_zero : Tendsto (fun M : ℕ ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + M + 1)) atTop (𝓝 0) := by
      have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
        (summable_geometric_two).comp_injective Nat.succ_injective
      simpa [Nat.add_assoc, Nat.add_comm] using
        tendsto_sum_nat_add (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))
    exact (tendsto_order.mp htail_zero).2 (ε / 2) (half_pos hε) |>.exists
  have hcoord_zero : ∀ n : ℕ, Tendsto (fun k ↦ distLevel (n + 1) (u k) lim) atTop (𝓝 0) := by
    intro n
    set sN := Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
    have : IsFiniteMeasure (volume.restrict sN) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hvol_zero : Tendsto (fun k ↦ (distSet sN (u k) lim).toReal) atTop (𝓝 0) := by
      have hInMeas : TendstoInMeasure (volume.restrict sN) (fun k ↦ (u k : ℝ → Colour))
          atTop (lim : ℝ → Colour) := by
        refine tendstoInMeasure_of_tendsto_ae
          (fun k ↦ (u k).toAEEqFun.aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_of_ae hae_eq_ev] with x hx
        rw [tendsto_atTop_nhds]
        intro U hU _
        obtain ⟨K, hK⟩ := eventually_atTop.mp hx
        exact ⟨K, fun k hk ↦ (hK k hk) ▸ hU⟩
      have hedist : Tendsto (fun k ↦ (volume.restrict sN)
          {x | (1 / 2 : ℝ≥0∞) ≤ edist ((u k : ℝ → Colour) x) ((lim : ℝ → Colour) x)})
          atTop (𝓝 0) :=
        hInMeas (1 / 2) (by norm_num)
      have heq_set : ∀ k : ℕ,
          (volume.restrict sN)
            {x | (1 / 2 : ℝ≥0∞) ≤ edist ((u k : ℝ → Colour) x) ((lim : ℝ → Colour) x)} =
          distSet sN (u k) lim := by
        intro k
        rw [Measure.restrict_apply' measurableSet_Icc, distSet_def]
        refine congrArg volume (Set.ext fun x ↦ ?_)
        simp only [mem_inter_iff, mem_ofPred_eq, edist_dist, dist, sN]
        split_ifs with h
        · simp [h]
        · simp [h, and_comm]
      simp_rw [heq_set] at hedist
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hedist
    have hmul := hvol_zero.const_mul (1 / (2 * ((n + 1 : ℕ) : ℝ)))
    rw [mul_zero] at hmul
    simpa only [distLevel_succ] using hmul
  have hfin_sum : Tendsto
      (fun k ↦ ∑ n ∈ Finset.range M, distLevel (n + 1) (u k) lim / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero fun n ↦ by
      simpa using (hcoord_zero n).div_const ((2 : ℝ) ^ (n + 1))
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfin_sum) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [ColouringSpace.dist_eq]
  have hsplit := (summable_colouringDist_term (u k) lim).sum_add_tsum_nat_add M
  rw [colouringDist, ← hsplit]
  have hhead :
      ∑ n ∈ Finset.range M, distLevel (n + 1) (u k) lim / (2 : ℝ) ^ (n + 1) < ε / 2 := by
    have hk0 := hK k hk
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ ↦
      div_nonneg (distLevel_nonneg _ _ _) (by positivity))] at hk0
  have htail_le : ∑' n : ℕ, distLevel (n + M + 1) (u k) lim / (2 : ℝ) ^ (n + M + 1) ≤
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + M + 1) := by
    refine ((summable_colouringDist_term (u k) lim).comp_injective
      (add_left_injective M)).tsum_le_tsum (fun n ↦ ?_)
      (((summable_geometric_two).comp_injective Nat.succ_injective).comp_injective
        (add_left_injective M))
    rw [one_div_pow]
    exact div_le_div_of_nonneg_right (distLevel_le_one _ _ _) (by positivity)
  linarith

/-- Instance registering `CompleteSpace ColouringSpace`. -/
instance ColouringSpace.instCompleteSpace : CompleteSpace ColouringSpace :=
  completeSpace_colouringSpace

end Papers.arxiv_2610_28376
