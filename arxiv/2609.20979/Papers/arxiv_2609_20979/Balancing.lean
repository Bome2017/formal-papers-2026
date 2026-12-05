module

/- Source paper attribution (adapted work):
   Title: "An elementary proof of the Komlós conjecture"
   Authors: Sankeerth Rao Karingula, Shachar Lovett
   Source: arXiv:2609.20979v2 (https://arxiv.org/abs/2609.20979v2)
   Copyright (c) 2026 Sankeerth Rao Karingula, Shachar Lovett. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: Section 5 of CC BY 4.0 (provided without warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
   this adapted work does not imply endorsement by the original authors. -/

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import PaperLib.Combinatorics.Discrepancy.Basic
public import Papers.arxiv_2609_20979.ShiftDistance

/-!
# The Splitting Operator, Shift-Distance Contraction, and Combinatorial Balancing

This module constructs the extra-bit splitting operator $T_v P$, proves mass preservation,
mean/overlap formulas, and shift-distance non-expansion in orthogonal directions, transfers the
operator explicitly onto `EuclideanSpace ℝ (Fin d)` / `EuclideanSpace ℝ (Fin (d + 1))` using
canonical `EuclideanSpace.snocCoordsLinearEquiv` and `EuclideanSpace.snocCoords`, and proves by
simultaneous induction across all real vector spaces that small shift distances at
$6 v_1, \dots, 6 v_n$ yield hypercube signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$
with $\mu(P) + \sum_{i=1}^n \varepsilon_i v_i \in \mathrm{conv}(\mathrm{supp}(P))$ (following
Karingula and Lovett, `arXiv:2609.20979`). All declarations reside in
`namespace Papers.«arxiv-2609.20979»`.

## Main declarations

- `splitProd`: the abstract splitting operator $T_v P$ mapping $P : E \to_0 \mathbb{R}$ to
  $(E \times \mathbb{R}) \to_0 \mathbb{R}$, assigning $\frac{1}{2}\max\{P(x+v), P(x-v)\}$ to
  $(x, 0)$ and $\frac{1}{2}\min\{P(x+v), P(x-v)\}$ to $(x, 1)$.
- `mean_splitProd`, `shiftDist_splitProd_le`: the split mean identity
  $\mu(T_v P) = (\mu(P), \frac{1 - \Delta(P, 2v)}{2})$ and the shift contraction inequality
  $\Delta(T_v P, (u, 0)) \le \Delta(P, u)$.
- `splitEuclidean`: explicit Euclidean splitting operator on `EuclideanSpace ℝ (Fin d)` obtained
  via `EuclideanSpace.snocCoordsLinearEquiv d`.
- `exists_signVector_mean_add_mem_convexHull_support`,
  `exists_signVector_mean_add_mem_convexHull_support_euclidean`: combinatorial vector-balancing
  from near-translation-invariance over any real module $E$ and specialized to
  `EuclideanSpace ℝ (Fin d)`.
- `exists_balancing_witness_euclideanSpace_fin_one`,
  `exists_not_mem_convexHull_without_shiftDist_bound`: concrete non-vacuity and
  hypothesis-sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

Source file: `komlos.tex` (Section 3, "From near invariance to
signed sums", and `\label{lemma:balancing}`):

- `\label{def:splitting}` (splitting operator $T_v P$ and parent availability):
  `splitProd`, `splitProd_def`, `splitProd_apply_zero`, `splitProd_apply_one`,
  `splitProd_apply_of_ne`, `snd_eq_zero_or_one_of_mem_support_splitProd`,
  `mem_support_add_or_sub_of_mem_support_splitProd_zero`,
  `mem_support_add_and_sub_of_mem_support_splitProd_one`, `splitEuclidean`,
  `splitEuclidean_def`, `splitEuclidean_snoc_zero`, `splitEuclidean_snoc_one`,
  `splitEuclidean_snoc_of_ne` (with `EuclideanSpace.snocCoords` and
  `EuclideanSpace.snocCoordsLinearEquiv` for $\bar u = (u, 0)$).
- `\label{eq:split-sum}` (marginal sum and total mass preservation):
  `mass_mono_of_nonneg`, `splitProd_apply_zero_add_one`, `mapDomain_fst_splitProd`,
  `mass_splitProd`, `splitProd_nonneg`, `isProbMeasure_splitProd`,
  `splitEuclidean_snoc_zero_add_one`, `mass_splitEuclidean`, `isProbMeasure_splitEuclidean`.
- `\label{eq:one-bit}` (one-bit probability and split mean formula):
  `eventProb_snd_eq_one_splitProd_eq_half_inf_mass`, `eventProb_snd_eq_one_splitProd_add`,
  `fst_mean_splitProd`, `eventProb_snd_eq_one_splitProd`, `mean_splitProd`,
  `eventProb_last_eq_one_splitEuclidean`, `mean_splitEuclidean`.
- `\label{claim:shift-contraction}` & `\label{eq:shift-contraction}` (shift distance
  contraction):
  `splitProd_mono`, `splitProd_translate`, `shiftDist_splitProd_le`,
  `shiftDist_splitEuclidean_snocCoords_le`.
- `\label{lemma:balancing}` (from near invariance to signed sums, plus sharpness witnesses):
  `exists_signVector_mean_add_mem_convexHull_support`,
  `exists_signVector_mean_add_mem_convexHull_support_euclidean`,
  `exists_balancing_witness_euclideanSpace_fin_one`,
  `exists_not_mem_convexHull_without_shiftDist_bound`.
-/

public section

namespace Papers.arxiv_2609_20979

open Finsupp
open Discrepancy

/-! ### Part 1: Abstract Splitting Operator `splitProd` -/

section MassMono

variable {X : Type*}

/-- Monotonicity of `Finsupp.mass` for pointwise nonnegative finitely supported functions: if
$0 \le A(x) \le B(x)$ for all $x \in X$, then $\mathrm{mass}(A) \le \mathrm{mass}(B)$. -/
theorem mass_mono_of_nonneg {A B : X →₀ ℝ} (hA : ∀ x, 0 ≤ A x) (hle : ∀ x, A x ≤ B x) :
    A.mass ≤ B.mass := by
  have hB : ∀ x, 0 ≤ B x := fun x ↦ (hA x).trans (hle x)
  have hsub : A.support ⊆ B.support := by
    intro x hx
    rw [mem_support_iff_pos_of_nonneg hA] at hx
    exact (mem_support_iff_pos_of_nonneg hB).mpr (hx.trans_le (hle x))
  rw [mass_apply, mass_apply, Finsupp.sum_of_support_subset A hsub (fun _ a ↦ a) (fun _ _ ↦ rfl),
    Finsupp.sum]
  exact Finset.sum_le_sum (fun x _ ↦ hle x)

end MassMono

section SplitProdGroup

private lemma mapDomain_prodMk_apply_same {E : Type*} (c : ℝ) (Q : E →₀ ℝ) (x : E) :
    Finsupp.mapDomain (fun z ↦ (z, c)) Q (x, c) = Q x :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1) Q x

private lemma mapDomain_prodMk_apply_of_ne {E : Type*} {c b : ℝ} (hbc : b ≠ c) (Q : E →₀ ℝ)
    (x : E) :
    Finsupp.mapDomain (fun z ↦ (z, c)) Q (x, b) = 0 := by
  by_contra hne
  obtain ⟨z, hz⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hne
  exact hbc (Prod.mk.inj hz).2.symm

private lemma sup_add_inf_finsupp {E : Type*} (Q₁ Q₂ : E →₀ ℝ) :
    (Q₁ ⊔ Q₂) + (Q₁ ⊓ Q₂) = Q₁ + Q₂ := by
  ext x
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.sup_apply, Finsupp.inf_apply]
  rcases le_total (Q₁ x) (Q₂ x) with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

variable {E : Type*} [AddCommGroup E]

/-- The splitting operator $T_v P$ on $(E \times \mathbb{R}) \to_0 \mathbb{R}$, assigning
$\frac{1}{2}\max\{P(x+v), P(x-v)\}$ to $(x, 0)$, $\frac{1}{2}\min\{P(x+v), P(x-v)\}$ to $(x, 1)$,
and $0$ whenever the second coordinate is neither $0$ nor $1$. -/
noncomputable def splitProd (v : E) (P : E →₀ ℝ) : (E × ℝ) →₀ ℝ :=
  (1 / 2 : ℝ) • Finsupp.mapDomain (fun x ↦ (x, (0 : ℝ))) (translate (-v) P ⊔ translate v P) +
    (1 / 2 : ℝ) • Finsupp.mapDomain (fun x ↦ (x, (1 : ℝ))) (translate (-v) P ⊓ translate v P)

/-- Unfolding formula for `splitProd`. -/
lemma splitProd_def (v : E) (P : E →₀ ℝ) :
    splitProd v P =
      (1 / 2 : ℝ) • Finsupp.mapDomain (fun x ↦ (x, (0 : ℝ)))
          (translate (-v) P ⊔ translate v P) +
        (1 / 2 : ℝ) • Finsupp.mapDomain (fun x ↦ (x, (1 : ℝ)))
          (translate (-v) P ⊓ translate v P) := by
  rfl

/-- Evaluation of `splitProd` at bit $0$:
$(T_v P)(x, 0) = \frac{1}{2}\max\{P(x+v), P(x-v)\}$. -/
@[simp, grind =]
theorem splitProd_apply_zero (v : E) (P : E →₀ ℝ) (x : E) :
    splitProd v P (x, 0) = (1 / 2 : ℝ) * max (P (x + v)) (P (x - v)) := by
  rw [splitProd_def, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mapDomain_prodMk_apply_same,
    mapDomain_prodMk_apply_of_ne zero_ne_one, mul_zero, add_zero, Finsupp.sup_apply,
    translate_apply, translate_apply, sub_neg_eq_add]

/-- Evaluation of `splitProd` at bit $1$:
$(T_v P)(x, 1) = \frac{1}{2}\min\{P(x+v), P(x-v)\}$. -/
@[simp, grind =]
theorem splitProd_apply_one (v : E) (P : E →₀ ℝ) (x : E) :
    splitProd v P (x, 1) = (1 / 2 : ℝ) * min (P (x + v)) (P (x - v)) := by
  rw [splitProd_def, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mapDomain_prodMk_apply_of_ne one_ne_zero, mapDomain_prodMk_apply_same, mul_zero, zero_add,
    Finsupp.inf_apply, translate_apply, translate_apply, sub_neg_eq_add]

/-- `splitProd` vanishes whenever the second coordinate is neither $0$ nor $1$. -/
theorem splitProd_apply_of_ne (v : E) (P : E →₀ ℝ) (x : E) {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    splitProd v P (x, b) = 0 := by
  rw [splitProd_def, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mapDomain_prodMk_apply_of_ne hb0,
    mapDomain_prodMk_apply_of_ne hb1, mul_zero, add_zero]

/-- Pointwise marginal identity $\sum_{b=0}^1 (T_v P)(x, b) = \frac{1}{2}(P(x+v) + P(x-v))$. -/
theorem splitProd_apply_zero_add_one (v : E) (P : E →₀ ℝ) (x : E) :
    splitProd v P (x, 0) + splitProd v P (x, 1) = (1 / 2 : ℝ) * (P (x + v) + P (x - v)) := by
  rw [splitProd_apply_zero, splitProd_apply_one, ← mul_add, max_add_min]

/-- First-coordinate marginal of `splitProd`:
$\mathrm{mapDomain}\,\mathrm{fst}\,(T_v P) = \frac{1}{2}((P - v) + (P + v))$. -/
theorem mapDomain_fst_splitProd (v : E) (P : E →₀ ℝ) :
    Finsupp.mapDomain Prod.fst (splitProd v P) =
      (1 / 2 : ℝ) • (translate (-v) P + translate v P) := by
  rw [splitProd_def, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have hid0 : Prod.fst ∘ (fun x : E ↦ (x, (0 : ℝ))) = id := rfl
  have hid1 : Prod.fst ∘ (fun x : E ↦ (x, (1 : ℝ))) = id := rfl
  rw [hid0, hid1, Finsupp.mapDomain_id, Finsupp.mapDomain_id, ← smul_add, sup_add_inf_finsupp]

/-- The splitting operator $T_v$ preserves total signed mass:
$\mathrm{mass}(T_v P) = \mathrm{mass}(P)$. -/
@[simp]
theorem mass_splitProd (v : E) (P : E →₀ ℝ) : (splitProd v P).mass = P.mass := by
  rw [← mass_mapDomain Prod.fst, mapDomain_fst_splitProd, mass_smul, mass_add, mass_translate,
    mass_translate]
  ring

/-- Pointwise nonnegativity is preserved by `splitProd`. -/
theorem splitProd_nonneg {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v : E) (p : E × ℝ) :
    0 ≤ splitProd v P p := by
  rcases p with ⟨x, b⟩
  by_cases hb0 : b = 0
  · subst hb0
    rw [splitProd_apply_zero]
    exact mul_nonneg (by norm_num) (le_max_of_le_left (hP (x + v)))
  · by_cases hb1 : b = 1
    · subst hb1
      rw [splitProd_apply_one]
      exact mul_nonneg (by norm_num) (le_min (hP (x + v)) (hP (x - v)))
    · rw [splitProd_apply_of_ne v P x hb0 hb1]

/-- The splitting operator maps finitely supported probability distributions on $E$ to finitely
supported probability distributions on $E \times \mathbb{R}$. -/
theorem isProbMeasure_splitProd {P : E →₀ ℝ} (hP : P.IsProbMeasure) (v : E) :
    (splitProd v P).IsProbMeasure := by
  rw [Finsupp.isProbMeasure_iff]
  exact ⟨splitProd_nonneg hP.nonneg v, by rw [mass_splitProd, hP.mass_eq_one]⟩

/-- Every state in $\mathrm{supp}(T_v P)$ has second coordinate equal to $0$ or $1$. -/
theorem snd_eq_zero_or_one_of_mem_support_splitProd {v : E} {P : E →₀ ℝ} {p : E × ℝ}
    (hp : p ∈ (splitProd v P).support) : p.2 = 0 ∨ p.2 = 1 := by
  by_contra hnot
  push Not at hnot
  have hzero : splitProd v P (p.1, p.2) = 0 := splitProd_apply_of_ne v P p.1 hnot.1 hnot.2
  exact (Finsupp.mem_support_iff.mp hp) hzero

/-- Every zero-bit state $(x, 0) \in \mathrm{supp}(T_v P)$ has at least one available parent
$x + v \in \mathrm{supp}(P)$ or $x - v \in \mathrm{supp}(P)$. -/
theorem mem_support_add_or_sub_of_mem_support_splitProd_zero {P : E →₀ ℝ}
    (hP : P.IsProbMeasure) {v x : E} (hx : (x, (0 : ℝ)) ∈ (splitProd v P).support) :
    x + v ∈ P.support ∨ x - v ∈ P.support := by
  have hpos : 0 < splitProd v P (x, 0) :=
    pos_of_mem_support_of_isProbMeasure (isProbMeasure_splitProd hP v) hx
  rw [splitProd_apply_zero] at hpos
  have hmax : 0 < max (P (x + v)) (P (x - v)) := by linarith
  rw [lt_max_iff] at hmax
  exact hmax.imp (mem_support_iff_pos_of_isProbMeasure hP).mpr
    (mem_support_iff_pos_of_isProbMeasure hP).mpr

/-- Every one-bit state $(x, 1) \in \mathrm{supp}(T_v P)$ has both parents available:
$x + v \in \mathrm{supp}(P)$ and $x - v \in \mathrm{supp}(P)$. -/
theorem mem_support_add_and_sub_of_mem_support_splitProd_one {P : E →₀ ℝ}
    (hP : P.IsProbMeasure) {v x : E} (hx : (x, (1 : ℝ)) ∈ (splitProd v P).support) :
    x + v ∈ P.support ∧ x - v ∈ P.support := by
  have hpos : 0 < splitProd v P (x, 1) :=
    pos_of_mem_support_of_isProbMeasure (isProbMeasure_splitProd hP v) hx
  rw [splitProd_apply_one] at hpos
  have hmin : 0 < min (P (x + v)) (P (x - v)) := by linarith
  rw [lt_min_iff] at hmin
  exact ⟨(mem_support_iff_pos_of_isProbMeasure hP).mpr hmin.1,
    (mem_support_iff_pos_of_isProbMeasure hP).mpr hmin.2⟩

/-- General formula for the $1$-bit event mass of `splitProd`:
$\Pr_{T_v P}[b = 1] = \frac{1}{2}\,\mathrm{mass}((P - v) \sqcap (P + v))$. -/
theorem eventProb_snd_eq_one_splitProd_eq_half_inf_mass (v : E) (P : E →₀ ℝ) :
    eventProb (splitProd v P) {p | p.2 = 1} =
      (1 / 2 : ℝ) * (translate (-v) P ⊓ translate v P).mass := by
  rw [splitProd_def, eventProb_add, eventProb_smul, eventProb_smul, eventProb_mapDomain,
    eventProb_mapDomain]
  have hpre0 : (fun x : E ↦ (x, (0 : ℝ))) ⁻¹' {p : E × ℝ | p.2 = 1} = ∅ := by
    ext x
    simp
  have hpre1 : (fun x : E ↦ (x, (1 : ℝ))) ⁻¹' {p : E × ℝ | p.2 = 1} = Set.univ := by
    ext x
    simp
  rw [hpre0, hpre1, eventProb_empty, eventProb_univ, mul_zero, zero_add]

/-- Group-level one-bit probability identity:
$\Pr_{(x, b) \sim T_v P}[b = 1] = \frac{1 - \Delta(P, v + v)}{2}$. -/
theorem eventProb_snd_eq_one_splitProd_add {P : E →₀ ℝ} (hP : P.IsProbMeasure) (v : E) :
    eventProb (splitProd v P) {p | p.2 = 1} = (1 - shiftDist P (v + v)) / 2 := by
  rw [eventProb_snd_eq_one_splitProd_eq_half_inf_mass,
    inf_translate_neg_translate_mass_eq_one_sub_shiftDist hP v]
  ring

/-- Order monotonicity of `splitProd` with respect to pointwise inequalities. -/
theorem splitProd_mono {P₁ P₂ : E →₀ ℝ} (h : ∀ x, P₁ x ≤ P₂ x) (v : E) (p : E × ℝ) :
    splitProd v P₁ p ≤ splitProd v P₂ p := by
  rcases p with ⟨x, b⟩
  by_cases hb0 : b = 0
  · subst hb0
    rw [splitProd_apply_zero, splitProd_apply_zero]
    exact mul_le_mul_of_nonneg_left (max_le_max (h (x + v)) (h (x - v))) (by norm_num)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [splitProd_apply_one, splitProd_apply_one]
      exact mul_le_mul_of_nonneg_left (min_le_min (h (x + v)) (h (x - v))) (by norm_num)
    · rw [splitProd_apply_of_ne v P₁ x hb0 hb1, splitProd_apply_of_ne v P₂ x hb0 hb1]

/-- Translation equivariance of `splitProd` in the first coordinate:
$T_v(P + u) = T_v P + (u, 0)$. -/
theorem splitProd_translate (v u : E) (P : E →₀ ℝ) :
    splitProd v (translate u P) = translate (u, 0) (splitProd v P) := by
  ext ⟨x, b⟩
  have hsub : ((x, b) : E × ℝ) - (u, 0) = (x - u, b) := by
    ext <;> simp
  rw [translate_apply, hsub]
  by_cases hb0 : b = 0
  · subst hb0
    rw [splitProd_apply_zero, splitProd_apply_zero, translate_apply, translate_apply]
    have h1 : x + v - u = x - u + v := by abel
    have h2 : x - v - u = x - u - v := by abel
    rw [h1, h2]
  · by_cases hb1 : b = 1
    · subst hb1
      rw [splitProd_apply_one, splitProd_apply_one, translate_apply, translate_apply]
      have h1 : x + v - u = x - u + v := by abel
      have h2 : x - v - u = x - u - v := by abel
      rw [h1, h2]
    · rw [splitProd_apply_of_ne v _ x hb0 hb1, splitProd_apply_of_ne v P (x - u) hb0 hb1]

/-- Shift distance contraction under `splitProd`: for any finitely supported probability
distribution $P : E \to_0 \mathbb{R}$ and shifts $u, v \in E$,
$\Delta(T_v P, (u, 0)) \le \Delta(P, u)$. -/
theorem shiftDist_splitProd_le {P : E →₀ ℝ} (hP : P.IsProbMeasure) (u v : E) :
    shiftDist (splitProd v P) (u, 0) ≤ shiftDist P u := by
  let H : E →₀ ℝ := P ⊓ translate u P
  have hH_nonneg : ∀ x, 0 ≤ H x := inf_nonneg hP.nonneg (isProbMeasure_translate hP u).nonneg
  have hle_meet : ∀ p : E × ℝ,
      splitProd v H p ≤ (splitProd v P ⊓ translate (u, 0) (splitProd v P)) p := by
    intro p
    rw [Finsupp.inf_apply, ← splitProd_translate]
    exact le_min (splitProd_mono (fun x ↦ inf_le_left) v p)
      (splitProd_mono (fun x ↦ inf_le_right) v p)
  have hmass_le : (splitProd v H).mass ≤
      (splitProd v P ⊓ translate (u, 0) (splitProd v P)).mass :=
    mass_mono_of_nonneg (splitProd_nonneg hH_nonneg v) hle_meet
  rw [mass_splitProd, inf_translate_mass_eq_one_sub_shiftDist hP u,
    inf_translate_mass_eq_one_sub_shiftDist (isProbMeasure_splitProd hP v) (u, 0)] at hmass_le
  linarith

end SplitProdGroup

section SplitProdModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-coordinate expectation of `splitProd`:
$\mu(T_v P)_1 = \mu(P)$ as opposite shifts $\pm v$ cancel. -/
theorem fst_mean_splitProd (v : E) (P : E →₀ ℝ) : (mean (splitProd v P)).1 = mean P := by
  rw [fst_mean, mapDomain_fst_splitProd, mean_smul, mean_add, mean_translate, mean_translate,
    smul_neg]
  have hcancel : (mean P + -(P.mass • v)) + (mean P + P.mass • v) = (2 : ℝ) • mean P := by
    rw [two_smul]
    abel
  rw [hcancel, smul_smul]
  norm_num

/-- One-bit probability formula over a real module:
$\Pr_{(x, b) \sim T_v P}[b = 1] = \frac{1 - \Delta(P, 2v)}{2}$. -/
theorem eventProb_snd_eq_one_splitProd {P : E →₀ ℝ} (hP : P.IsProbMeasure) (v : E) :
    eventProb (splitProd v P) {p | p.2 = 1} = (1 - shiftDist P ((2 : ℝ) • v)) / 2 := by
  rw [eventProb_snd_eq_one_splitProd_add hP v, two_smul]

/-- Complete mean formula for `splitProd`:
$\mu(T_v P) = \bigl(\mu(P), \frac{1 - \Delta(P, 2v)}{2}\bigr)$. -/
theorem mean_splitProd {P : E →₀ ℝ} (hP : P.IsProbMeasure) (v : E) :
    mean (splitProd v P) = (mean P, (1 - shiftDist P ((2 : ℝ) • v)) / 2) := by
  refine Prod.ext (fst_mean_splitProd v P) ?_
  rw [snd_mean_eq_eventProb_of_support_zero_one
    (fun _ hp ↦ snd_eq_zero_or_one_of_mem_support_splitProd hp),
    eventProb_snd_eq_one_splitProd hP v]

end SplitProdModule

/-! ### Part 2: General Combinatorial Balancing via One Split and Markov Pullback -/

section GeneralBalancing

private lemma abs_sign_choice_sub_le_one {a : ℝ} (ha : |a| ≤ 2) :
    |(if 0 ≤ a then (1 : ℝ) else -1) - a| ≤ 1 := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  split_ifs with h0
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isProbMeasure_convex_pair {E : Type*} (x y : E) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (t • Finsupp.single x (1 : ℝ) + (1 - t) • Finsupp.single y (1 : ℝ)).IsProbMeasure := by
  rw [isProbMeasure_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hx := (isProbMeasure_single x).nonneg z
    have hy := (isProbMeasure_single y).nonneg z
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht0 hx) (mul_nonneg (sub_nonneg.mpr ht1) hy)
  · rw [mass_add, mass_smul, mass_smul, mass_single, mass_single]
    ring

private lemma support_convex_pair_subset {E : Type*} {x y : E} {S : Finset E}
    (hx : x ∈ S) (hy : y ∈ S) (t : ℝ) :
    (t • Finsupp.single x (1 : ℝ) + (1 - t) • Finsupp.single y (1 : ℝ)).support ⊆ S := by
  intro z hz
  by_contra hzS
  have hzx : z ≠ x := fun h ↦ hzS (h ▸ hx)
  have hzy : z ≠ y := fun h ↦ hzS (h ▸ hy)
  apply Finsupp.mem_support_iff.mp hz
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy, mul_zero, add_zero]

/-- Simultaneous-dimension combinatorial balancing theorem over any real vector space $E$: if $P$
is a finitely supported probability distribution on $E$ satisfying
$\Delta(P, 6 v_i) \le \frac{1}{3}$ for every $i \in \mathrm{Fin}\,n$, then there exists a
hypercube sign vector $\varepsilon : \mathrm{Fin}\,n \to \mathbb{R}$ with
$\varepsilon_i \in \{-1, 1\}$ such that
$\mu(P) + \sum_{i=1}^n \varepsilon_i v_i \in \mathrm{conv}(\mathrm{supp}(P))$. -/
theorem exists_signVector_mean_add_mem_convexHull_support
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin n → E) {P : E →₀ ℝ} (hP : P.IsProbMeasure)
    (hshift : ∀ i : Fin n, shiftDist P ((6 : ℝ) • v i) ≤ 1 / 3) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      mean P + ∑ i : Fin n, ε i • v i ∈ convexHull ℝ (P.support : Set E) := by
  induction n generalizing E with
  | zero =>
    refine ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin 0), ?_⟩
    simpa using mean_mem_convexHull_support hP
  | succ n ih =>
    classical
    let vn : E := v (Fin.last n)
    let Q : (E × ℝ) →₀ ℝ := splitProd ((3 : ℝ) • vn) P
    have hQ : Q.IsProbMeasure := isProbMeasure_splitProd hP ((3 : ℝ) • vn)
    let β : ℝ := eventProb Q {p | p.2 = 1}
    have h2_3 : (2 : ℝ) • ((3 : ℝ) • vn) = (6 : ℝ) • vn := by
      rw [smul_smul]
      norm_num
    have hβ_eq : β = (1 - shiftDist P ((6 : ℝ) • vn)) / 2 := by
      change eventProb (splitProd ((3 : ℝ) • vn) P) {p | p.2 = 1} = _
      rw [eventProb_snd_eq_one_splitProd hP ((3 : ℝ) • vn), h2_3]
    have hβ_ge : 1 / 3 ≤ β := by linarith [hβ_eq, hshift (Fin.last n)]
    have hQ_mean : mean Q = (mean P, β) := by
      change mean (splitProd ((3 : ℝ) • vn) P) = (mean P, β)
      rw [mean_splitProd hP ((3 : ℝ) • vn), h2_3, ← hβ_eq]
    let v' : Fin n → E × ℝ := fun i ↦ (v i.castSucc, 0)
    have hshift' : ∀ i : Fin n, shiftDist Q ((6 : ℝ) • v' i) ≤ 1 / 3 := by
      intro i
      have hsmul : (6 : ℝ) • v' i = ((6 : ℝ) • v i.castSucc, 0) := by
        simp [v']
      rw [hsmul]
      exact (shiftDist_splitProd_le hP ((6 : ℝ) • v i.castSucc) ((3 : ℝ) • vn)).trans
        (hshift i.castSucc)
    obtain ⟨ε', hε', hconvQ⟩ := ih v' hQ hshift'
    let s : E := ∑ i : Fin n, ε' i • v i.castSucc
    have hsum_v' : ∑ i : Fin n, ε' i • v' i = (s, 0) := by
      ext1
      · simp [v', s, Prod.fst_sum]
      · simp [v', Prod.snd_sum]
    have hptQ : (mean P + s, β) ∈ convexHull ℝ (Q.support : Set (E × ℝ)) := by
      have heq : mean Q + ∑ i : Fin n, ε' i • v' i = (mean P + s, β) := by
        rw [hQ_mean, hsum_v']
        ext <;> simp
      exact heq ▸ hconvQ
    obtain ⟨R, hR, hR_supp, hR_mean⟩ :=
      exists_isProbMeasure_finset_support_subset_and_mean_eq hptQ
    have hR_zero_one : ∀ p ∈ R.support, p.2 = 0 ∨ p.2 = 1 :=
      fun p hp ↦ snd_eq_zero_or_one_of_mem_support_splitProd (hR_supp hp)
    have hR_prob1 : eventProb R {p | p.2 = 1} = β := by
      rw [← snd_mean_eq_eventProb_of_support_zero_one hR_zero_one, hR_mean]
    have hR_prob0 : eventProb R {p | p.2 = 0} = 1 - β := by
      rw [eventProb_snd_eq_zero_of_support_zero_one hR hR_zero_one, hR_prob1]
    -- Deterministic parent choice σ(x) ∈ {-1, 1} for zero-bit states (x, 0)
    let σ : E → ℝ := fun x ↦ if x + (3 : ℝ) • vn ∈ P.support then 1 else -1
    have hσ_abs : ∀ x : E, |σ x| = 1 := by
      intro x
      dsimp [σ]
      split_ifs <;> norm_num
    let a : ℝ := ∑ p ∈ R.support with p.2 = 0, R p * (3 * σ p.1)
    have ha_le_two : |a| ≤ 2 := by
      have habs : |a| ≤ ∑ p ∈ R.support with p.2 = 0, |R p * (3 * σ p.1)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∑ p ∈ R.support with p.2 = 0, |R p * (3 * σ p.1)| =
          (∑ p ∈ R.support with p.2 = 0, R p) * 3 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hR.nonneg p), hσ_abs p.1]
        norm_num
      have hprob0_sum : ∑ p ∈ R.support with p.2 = 0, R p = 1 - β := by
        simpa [eventProb_def] using hR_prob0
      linarith
    let εn : ℝ := if 0 ≤ a then 1 else -1
    have hεn_sub : |εn - a| ≤ 1 := abs_sign_choice_sub_le_one ha_le_two
    obtain ⟨hsub_lo, hsub_hi⟩ := abs_le.mp hεn_sub
    let t : ℝ := 1 / 2 + (εn - a) / (6 * β)
    have h6β_ne : 6 * β ≠ 0 := by linarith
    have ht_eq : 6 * β * t = 3 * β + (εn - a) := by
      dsimp [t]
      field_simp
      ring
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith
    have ht_coeff : β * (3 * (2 * t - 1)) = εn - a := by linarith
    -- Markov pullback kernel K : E × ℝ → (E →₀ ℝ)
    let K : E × ℝ → (E →₀ ℝ) := fun p ↦
      if p.2 = 1 then
        t • Finsupp.single (p.1 + (3 : ℝ) • vn) 1 +
          (1 - t) • Finsupp.single (p.1 - (3 : ℝ) • vn) 1
      else
        Finsupp.single (p.1 + (3 * σ p.1) • vn) 1
    have hK_prob : ∀ p : E × ℝ, (K p).IsProbMeasure := by
      intro p
      dsimp [K]
      split_ifs
      · exact isProbMeasure_convex_pair _ _ ht0 ht1
      · exact isProbMeasure_single _
    have hK_supp : ∀ p ∈ R.support, (K p).support ⊆ P.support := by
      rintro ⟨x, b⟩ hp
      rcases hR_zero_one (x, b) hp with hp0 | hp1
      · dsimp at hp0
        subst hp0
        have hpQ : (x, (0 : ℝ)) ∈ Q.support := hR_supp hp
        have hpar := mem_support_add_or_sub_of_mem_support_splitProd_zero hP hpQ
        have hmemP : x + (3 * σ x) • vn ∈ P.support := by
          dsimp [σ]
          split_ifs with hplus
          · simpa using hplus
          · rcases hpar with h1 | h2
            · exact absurd h1 hplus
            · have hsub_eq : x + (3 * (-1 : ℝ)) • vn = x - (3 : ℝ) • vn := by
                rw [show (3 : ℝ) * (-1 : ℝ) = -3 by norm_num, neg_smul, sub_eq_add_neg]
              exact hsub_eq ▸ h2
        simp only [K, zero_ne_one, ↓reduceIte]
        exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hmemP)
      · dsimp at hp1
        subst hp1
        have hpQ : (x, (1 : ℝ)) ∈ Q.support := hR_supp hp
        obtain ⟨hplus, hminus⟩ := mem_support_add_and_sub_of_mem_support_splitProd_one hP hpQ
        simp only [K, ↓reduceIte]
        exact support_convex_pair_subset hplus hminus t
    let S : E →₀ ℝ := Finsupp.linearCombination ℝ K R
    have hS_prob : S.IsProbMeasure := hR.linearCombination hK_prob
    have hS_supp : S.support ⊆ P.support := support_linearCombination_subset hK_supp
    -- Compute μ(S) = μ(P) + s + εn • vn
    let c : E × ℝ → ℝ := fun p ↦ if p.2 = 1 then 3 * (2 * t - 1) else 3 * σ p.1
    have hK_mean : ∀ p : E × ℝ, mean (K p) = p.1 + c p • vn := by
      intro p
      dsimp [K, c]
      split_ifs with hp1
      · simp only [mean_add, mean_smul, mean_single, one_smul]
        module
      · simp only [mean_single, one_smul]
    have hS_mean : mean S = (mean P + s) + εn • vn := by
      change mean (Finsupp.linearCombination ℝ K R) = (mean P + s) + εn • vn
      rw [mean_linearCombination]
      have hdecomp : R.sum (fun p w ↦ w • mean (K p)) =
          (∑ p ∈ R.support, R p • p.1) + (∑ p ∈ R.support, R p * c p) • vn := by
        rw [Finsupp.sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p _ ↦ ?_)
        rw [hK_mean p, smul_add, mul_smul]
      have hfst : ∑ p ∈ R.support, R p • p.1 = mean P + s := by
        have h1 := fst_mean_eq_sum R
        rw [hR_mean] at h1
        exact h1.symm
      have hcoeff : ∑ p ∈ R.support, R p * c p = εn := by
        rw [← Finset.sum_filter_add_sum_filter_not R.support (fun p : E × ℝ ↦ p.2 = 1)]
        have hpart1 : ∑ p ∈ R.support with p.2 = 1, R p * c p = εn - a := by
          have hcongr1 : ∑ p ∈ R.support with p.2 = 1, R p * c p =
              (∑ p ∈ R.support with p.2 = 1, R p) * (3 * (2 * t - 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun p hp ↦ ?_)
            have hp1 : p.2 = 1 := (Finset.mem_filter.mp hp).2
            simp [c, hp1]
          have hprob1_sum : ∑ p ∈ R.support with p.2 = 1, R p = β := by
            simpa [eventProb_def] using hR_prob1
          rw [hcongr1, hprob1_sum, ht_coeff]
        have hflt0 : {p ∈ R.support | ¬p.2 = 1} = {p ∈ R.support | p.2 = 0} := by
          refine Finset.filter_congr (fun p hp ↦ ?_)
          rcases hR_zero_one p hp with hp0 | hp1
          · simp [hp0]
          · simp [hp1]
        have hpart0 : ∑ p ∈ R.support with ¬p.2 = 1, R p * c p = a := by
          rw [hflt0]
          refine Finset.sum_congr rfl (fun p hp ↦ ?_)
          have hp0 : p.2 = 0 := (Finset.mem_filter.mp hp).2
          have hne1 : p.2 ≠ 1 := by linarith
          simp [c, hne1]
        rw [hpart1, hpart0, sub_add_cancel]
      rw [hdecomp, hfst, hcoeff]
    let ε : Fin (n + 1) → ℝ := Fin.snoc ε' εn
    have hε : Discrepancy.IsSignVector ε := by
      rw [Discrepancy.isSignVector_iff]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [ε, Fin.snoc_last, εn]
        split_ifs <;> simp
      · simp only [ε, Fin.snoc_castSucc]
        exact Discrepancy.isSignVector_iff.mp hε' i
    have hsum_ε : mean P + ∑ j : Fin (n + 1), ε j • v j = mean S := by
      rw [Fin.sum_univ_castSucc]
      simp only [ε, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hS_mean, add_assoc]
    refine ⟨ε, hε, ?_⟩
    rw [hsum_ε]
    exact mean_mem_convexHull_of_support_subset hS_prob (Finset.coe_subset.mpr hS_supp)

end GeneralBalancing

/-! ### Part 3: Explicit Euclidean Splitting Operator and Euclidean Balancing -/

section EuclideanSplit

variable {d : ℕ}

/-- Explicit $\mathbb{R}^d \to \mathbb{R}^{d+1}$ splitting operator $T_v P$ on
`EuclideanSpace ℝ (Fin d) →₀ ℝ`, obtained by pushing `splitProd v P` forward along
`EuclideanSpace.snocCoordsLinearEquiv d`. -/
noncomputable def splitEuclidean (v : EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) : EuclideanSpace ℝ (Fin (d + 1)) →₀ ℝ :=
  Finsupp.mapDomain (EuclideanSpace.snocCoordsLinearEquiv d) (splitProd v P)

/-- Unfolding formula for `splitEuclidean`. -/
lemma splitEuclidean_def (v : EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    splitEuclidean v P =
      Finsupp.mapDomain (EuclideanSpace.snocCoordsLinearEquiv d) (splitProd v P) := by
  rfl

/-- Evaluation of `splitEuclidean` at `(x, 0)` in $\mathbb{R}^{d+1}$:
$(T_v P)(x, 0) = \frac{1}{2}\max\{P(x+v), P(x-v)\}$. -/
@[simp]
theorem splitEuclidean_snoc_zero (v x : EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    splitEuclidean v P (x.snocCoords 0) =
      (1 / 2 : ℝ) * max (P (x + v)) (P (x - v)) := by
  rw [splitEuclidean_def, ← EuclideanSpace.snocCoordsLinearEquiv_apply d (x, 0),
    Finsupp.mapDomain_apply_of_injective
      (EuclideanSpace.snocCoordsLinearEquiv d).injective _ (x, 0),
    splitProd_apply_zero]

/-- Evaluation of `splitEuclidean` at `(x, 1)` in $\mathbb{R}^{d+1}$:
$(T_v P)(x, 1) = \frac{1}{2}\min\{P(x+v), P(x-v)\}$. -/
@[simp]
theorem splitEuclidean_snoc_one (v x : EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    splitEuclidean v P (x.snocCoords 1) =
      (1 / 2 : ℝ) * min (P (x + v)) (P (x - v)) := by
  rw [splitEuclidean_def, ← EuclideanSpace.snocCoordsLinearEquiv_apply d (x, 1),
    Finsupp.mapDomain_apply_of_injective
      (EuclideanSpace.snocCoordsLinearEquiv d).injective _ (x, 1),
    splitProd_apply_one]

/-- `splitEuclidean` vanishes whenever the last coordinate is neither $0$ nor $1$. -/
theorem splitEuclidean_snoc_of_ne (v x : EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    splitEuclidean v P (x.snocCoords b) = 0 := by
  rw [splitEuclidean_def, ← EuclideanSpace.snocCoordsLinearEquiv_apply d (x, b),
    Finsupp.mapDomain_apply_of_injective
      (EuclideanSpace.snocCoordsLinearEquiv d).injective _ (x, b),
    splitProd_apply_of_ne v P x hb0 hb1]

/-- Euclidean marginal sum identity:
$\sum_{b=0}^1 (T_v P)(x, b) = \frac{1}{2}(P(x+v) + P(x-v))$. -/
theorem splitEuclidean_snoc_zero_add_one (v x : EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    splitEuclidean v P (x.snocCoords 0) + splitEuclidean v P (x.snocCoords 1) =
      (1 / 2 : ℝ) * (P (x + v) + P (x - v)) := by
  rw [splitEuclidean_snoc_zero, splitEuclidean_snoc_one, ← mul_add, max_add_min]

/-- Total signed mass preservation for `splitEuclidean`. -/
@[simp]
theorem mass_splitEuclidean (v : EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    (splitEuclidean v P).mass = P.mass := by
  rw [splitEuclidean_def, Finsupp.mass_mapDomain, mass_splitProd]

/-- `splitEuclidean` preserves finitely supported probability distributions. -/
theorem isProbMeasure_splitEuclidean {P : EuclideanSpace ℝ (Fin d) →₀ ℝ}
    (hP : P.IsProbMeasure) (v : EuclideanSpace ℝ (Fin d)) :
    (splitEuclidean v P).IsProbMeasure :=
  (isProbMeasure_splitProd hP v).mapDomain (EuclideanSpace.snocCoordsLinearEquiv d)

/-- Euclidean one-bit probability identity:
$\Pr_{y \sim T_v P}[y_{d+1} = 1] = \frac{1 - \Delta(P, 2v)}{2}$. -/
theorem eventProb_last_eq_one_splitEuclidean {P : EuclideanSpace ℝ (Fin d) →₀ ℝ}
    (hP : P.IsProbMeasure) (v : EuclideanSpace ℝ (Fin d)) :
    eventProb (splitEuclidean v P) {y | y (Fin.last d) = 1} =
      (1 - shiftDist P ((2 : ℝ) • v)) / 2 := by
  rw [splitEuclidean_def, eventProb_mapDomain]
  have hpre :
      EuclideanSpace.snocCoordsLinearEquiv d ⁻¹'
        {y : EuclideanSpace ℝ (Fin (d + 1)) | y (Fin.last d) = 1} =
        {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 = 1} := by
    ext ⟨x, b⟩
    simp
  rw [hpre, eventProb_snd_eq_one_splitProd hP v]

/-- Euclidean split mean identity:
$\mu(T_v P) = \bigl(\mu(P), \frac{1 - \Delta(P, 2v)}{2}\bigr)$ in $\mathbb{R}^{d+1}$. -/
theorem mean_splitEuclidean {P : EuclideanSpace ℝ (Fin d) →₀ ℝ} (hP : P.IsProbMeasure)
    (v : EuclideanSpace ℝ (Fin d)) :
    mean (splitEuclidean v P) =
      (mean P).snocCoords ((1 - shiftDist P ((2 : ℝ) • v)) / 2) := by
  have hcoe : (EuclideanSpace.snocCoordsLinearEquiv d :
      EuclideanSpace ℝ (Fin d) × ℝ → _) =
      (EuclideanSpace.snocCoordsLinearEquiv d).toLinearMap := rfl
  rw [splitEuclidean_def, hcoe, mean_mapDomain_linearMap, mean_splitProd hP v, ← hcoe,
    EuclideanSpace.snocCoordsLinearEquiv_apply]

/-- Shift-distance contraction on $\mathbb{R}^{d+1}$:
$\Delta(T_v P, \bar u) \le \Delta(P, u)$ where $\bar u = (u, 0)$. -/
theorem shiftDist_splitEuclidean_snocCoords_le {P : EuclideanSpace ℝ (Fin d) →₀ ℝ}
    (hP : P.IsProbMeasure) (u v : EuclideanSpace ℝ (Fin d)) :
    shiftDist (splitEuclidean v P) (u.snocCoords 0) ≤ shiftDist P u := by
  rw [splitEuclidean_def, ← EuclideanSpace.snocCoordsLinearEquiv_apply d (u, 0)]
  exact (shiftDist_mapDomain_linearMap_le (EuclideanSpace.snocCoordsLinearEquiv d).toLinearMap
    (splitProd v P) (u, 0)).trans (shiftDist_splitProd_le hP u v)

end EuclideanSplit

section EuclideanBalancing

/-- From near translation invariance to signed sums in $\mathbb{R}^d$: for any vectors
$v_1, \dots, v_n \in \mathbb{R}^d$ and any finitely supported probability distribution $P$ on
$\mathbb{R}^d$ satisfying $\Delta(P, 6 v_i) \le \frac{1}{3}$ for all $i \in \mathrm{Fin}\,n$,
there exist hypercube signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ such that
$\mu(P) + \sum_{i=1}^n \varepsilon_i v_i \in \mathrm{conv}(\mathrm{supp}(P))$. -/
theorem exists_signVector_mean_add_mem_convexHull_support_euclidean {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {P : EuclideanSpace ℝ (Fin d) →₀ ℝ} (hP : P.IsProbMeasure)
    (hshift : ∀ i : Fin n, shiftDist P ((6 : ℝ) • v i) ≤ 1 / 3) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      mean P + ∑ i : Fin n, ε i • v i ∈
        convexHull ℝ (P.support : Set (EuclideanSpace ℝ (Fin d))) :=
  exists_signVector_mean_add_mem_convexHull_support v hP hshift

/-! ### Part 4: Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the $4$-point uniform
distribution on $\{-9 e_0, -3 e_0, 3 e_0, 9 e_0\}$ is a mean-zero finitely supported probability
distribution satisfying $\Delta(P, 6 e_0) \le \frac{1}{4} \le \frac{1}{3}$ for the unit vector
$v_0 = e_0$, so the balancing hypotheses are jointly inhabited and yield a hypercube sign vector
shifting the mean inside $\mathrm{conv}(\mathrm{supp}(P))$. -/
theorem exists_balancing_witness_euclideanSpace_fin_one :
    ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) (P : EuclideanSpace ℝ (Fin 1) →₀ ℝ),
      v 0 ≠ 0 ∧ P.IsProbMeasure ∧ mean P = 0 ∧
        (∀ i : Fin 1, shiftDist P ((6 : ℝ) • v i) ≤ 1 / 3) ∧
        ∃ ε : Fin 1 → ℝ, Discrepancy.IsSignVector ε ∧
          mean P + ∑ i : Fin 1, ε i • v i ∈
            convexHull ℝ (P.support : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let P : EuclideanSpace ℝ (Fin 1) →₀ ℝ :=
    (1 / 4 : ℝ) • Finsupp.single ((-9 : ℝ) • e₀) 1 +
      (1 / 4 : ℝ) • Finsupp.single ((-3 : ℝ) • e₀) 1 +
      (1 / 4 : ℝ) • Finsupp.single ((3 : ℝ) • e₀) 1 +
      (1 / 4 : ℝ) • Finsupp.single ((9 : ℝ) • e₀) 1
  have he₀_ne : v 0 ≠ 0 := by
    intro h
    have hc : (v 0) 0 = 0 := by simp [h]
    simp [v, e₀] at hc
  have hP : P.IsProbMeasure := by
    rw [Finsupp.isProbMeasure_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · have h1 := (Finsupp.isProbMeasure_single ((-9 : ℝ) • e₀)).nonneg x
      have h2 := (Finsupp.isProbMeasure_single ((-3 : ℝ) • e₀)).nonneg x
      have h3 := (Finsupp.isProbMeasure_single ((3 : ℝ) • e₀)).nonneg x
      have h4 := (Finsupp.isProbMeasure_single ((9 : ℝ) • e₀)).nonneg x
      simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [P, Finsupp.mass_add, Finsupp.mass_smul, Finsupp.mass_single]
      norm_num
  have hmean : mean P = 0 := by
    simp only [P, mean_add, mean_smul, mean_single, one_smul]
    module
  have hshift : ∀ i : Fin 1, shiftDist P ((6 : ℝ) • v i) ≤ 1 / 3 := by
    intro i
    have hi : v i = e₀ := rfl
    rw [hi, shiftDist_eq_half_l1Norm_sub]
    have hs1 : (-9 : ℝ) • e₀ + (6 : ℝ) • e₀ = (-3 : ℝ) • e₀ := by module
    have hs2 : (-3 : ℝ) • e₀ + (6 : ℝ) • e₀ = (3 : ℝ) • e₀ := by module
    have hs3 : (3 : ℝ) • e₀ + (6 : ℝ) • e₀ = (9 : ℝ) • e₀ := by module
    have hs4 : (9 : ℝ) • e₀ + (6 : ℝ) • e₀ = (15 : ℝ) • e₀ := by module
    have htele : P - translate ((6 : ℝ) • e₀) P =
        (1 / 4 : ℝ) • Finsupp.single ((-9 : ℝ) • e₀) 1 +
          (-(1 / 4 : ℝ)) • Finsupp.single ((15 : ℝ) • e₀) 1 := by
      simp only [P, translate_add_finsupp, translate_smul_finsupp,
        translate_single, hs1, hs2, hs3, hs4]
      module
    have hl1 : (P - translate ((6 : ℝ) • e₀) P).l1Norm ≤ 1 / 2 := by
      rw [htele]
      refine (Finsupp.l1Norm_add_le _ _).trans ?_
      simp only [Finsupp.l1Norm_smul, Finsupp.l1Norm_single]
      norm_num
    linarith
  exact ⟨v, P, he₀_ne, hP, hmean, hshift,
    exists_signVector_mean_add_mem_convexHull_support_euclidean v hP hshift⟩

/-- Hypothesis-sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`: without the shift-distance
bound $\Delta(P, 6 v_i) \le \frac{1}{3}$, the two-point uniform distribution $P$ on
$\{-e_0, e_0\}$ (with $\mu(P) = 0$) and vector $v_0 = 2 e_0$ satisfy
$\Delta(P, 6 v_0) = 1 > \frac{1}{3}$ and
$\mu(P) + \sum_i \varepsilon_i v_i \notin \mathrm{conv}(\mathrm{supp}(P))$ for every
hypercube sign vector $\varepsilon \in \{-1, 1\}^1$. -/
theorem exists_not_mem_convexHull_without_shiftDist_bound :
    ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) (P : EuclideanSpace ℝ (Fin 1) →₀ ℝ),
      P.IsProbMeasure ∧ mean P = 0 ∧ shiftDist P ((6 : ℝ) • v 0) = 1 ∧
        ∀ ε : Fin 1 → ℝ, Discrepancy.IsSignVector ε →
          mean P + ∑ i : Fin 1, ε i • v i ∉
            convexHull ℝ (P.support : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • e₀
  let P : EuclideanSpace ℝ (Fin 1) →₀ ℝ :=
    (1 / 2 : ℝ) • Finsupp.single (-e₀) 1 + (1 / 2 : ℝ) • Finsupp.single e₀ 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hP : P.IsProbMeasure := by
    rw [Finsupp.isProbMeasure_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · have h1 := (Finsupp.isProbMeasure_single (-e₀)).nonneg x
      have h2 := (Finsupp.isProbMeasure_single e₀).nonneg x
      simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [P, Finsupp.mass_add, Finsupp.mass_smul, Finsupp.mass_single]
      norm_num
  have hmean : mean P = 0 := by
    simp only [P, mean_add, mean_smul, mean_single, one_smul]
    module
  have hsupp_bound : ∀ x ∈ P.support, |x 0| ≤ 1 := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hx_neg : x ≠ -e₀ := by
      intro h
      subst h
      simp [he₀0] at hgt
    have hx_pos : x ≠ e₀ := by
      intro h
      subst h
      simp [he₀0] at hgt
    apply Finsupp.mem_support_iff.mp hx
    simp only [P, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hx_neg, Finsupp.single_eq_of_ne hx_pos, mul_zero, add_zero]
  have hdisj : Disjoint P.support (translate ((6 : ℝ) • v 0) P).support := by
    rw [Finset.disjoint_left]
    intro x hxP hxT
    rw [mem_support_translate_iff] at hxT
    have hx1 : |x 0| ≤ 1 := hsupp_bound x hxP
    have hx2 : |(x - (6 : ℝ) • v 0) 0| ≤ 1 := hsupp_bound _ hxT
    have hcoord : (x - (6 : ℝ) • v 0) 0 = x 0 - 12 := by
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀0]
      ring
    rw [hcoord] at hx2
    linarith [abs_le.mp hx1, abs_le.mp hx2]
  have hshift1 : shiftDist P ((6 : ℝ) • v 0) = 1 :=
    (shiftDist_eq_one_iff_disjoint_support hP ((6 : ℝ) • v 0)).mpr hdisj
  refine ⟨v, P, hP, hmean, hshift1, fun ε hε hmem ↦ ?_⟩
  let proj0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  let B : Set (EuclideanSpace ℝ (Fin 1)) := proj0 ⁻¹' Set.Icc (-1 : ℝ) 1
  have hB_conv : Convex ℝ B := (convex_Icc (-1 : ℝ) 1).linear_preimage proj0
  have hsubB : (P.support : Set (EuclideanSpace ℝ (Fin 1))) ⊆ B := by
    intro x hx
    exact abs_le.mp (hsupp_bound x (Finset.mem_coe.mp hx))
  have hinB : mean P + ∑ i : Fin 1, ε i • v i ∈ B := convexHull_min hsubB hB_conv hmem
  have hval : |(mean P + ∑ i : Fin 1, ε i • v i) 0| ≤ 1 := abs_le.mpr hinB
  have hcoord : |(mean P + ∑ i : Fin 1, ε i • v i) 0| = 2 := by
    rw [hmean, zero_add, Fin.sum_univ_one]
    simp only [v, PiLp.smul_apply, smul_eq_mul, he₀0, mul_one, abs_mul, hε.abs_eq_one 0, one_mul]
    norm_num
  linarith

end EuclideanBalancing

end Papers.arxiv_2609_20979
