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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Continuous Abelian Squares and Disagreement Measures

This module sets up the foundational three-colour alphabet $\{R, G, B\}$, interval colour-measure
functionals $X_{\mathrm{left}}(U, f)$ and $X_{\mathrm{right}}(U, f)$, continuous abelian squares,
avoidance predicates, and disagreement measures $d_I(f, g)$ and $d_{\mathbb{R}}(f, g)$ under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».Colour`: the three-element alphabet $\{R, G, B\}$.
- `Papers.«arxiv-2610.28376».IsColourPerm`: predicate that $(X, Y, Z)$ is a permutation of
  $(R, G, B)$.
- `Papers.«arxiv-2610.28376».colourLeft`, `Papers.«arxiv-2610.28376».colourRight`: Lebesgue
  measures $X_{\mathrm{left}}(U, f)$ and $X_{\mathrm{right}}(U, f)$ of colour $X$ in the left and
  right halves of a closed interval $U = [m - \ell, m + \ell]$.
- `Papers.«arxiv-2610.28376».IsAbelianSquare`, `Papers.«arxiv-2610.28376».AvoidsAbelianSquares`,
  `Papers.«arxiv-2610.28376».AvoidsAbelianSquaresOn`: continuous abelian squares and avoidance
  predicates.
- `Papers.«arxiv-2610.28376».distSet`, `Papers.«arxiv-2610.28376».distReal`: disagreement
  measures $d_I(f, g)$ and $d_{\mathbb{R}}(f, g)$, together with the disjoint-halves perturbation
  and imbalance criteria.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Section 1 (abelian square
  definition) and Section 2 (`sec:setup`, `eq:equilibrium`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The three-colour alphabet $\{R, G, B\}$ used for measurable colourings of $\mathbb{R}$. -/
inductive Colour : Type
  | R : Colour
  | G : Colour
  | B : Colour
  deriving DecidableEq, Inhabited

namespace Colour

/-- Equivalence between `Colour` and `Fin 3`. -/
def toFin3 : Colour ≃ Fin 3 where
  toFun
    | .R => 0
    | .G => 1
    | .B => 2
  invFun
    | ⟨0, _⟩ => .R
    | ⟨1, _⟩ => .G
    | ⟨2, _⟩ => .B
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite-type structure on `Colour` with universe $\{R, G, B\}$. -/
instance instFintype : Fintype Colour where
  elems := {.R, .G, .B}
  complete c := by cases c <;> simp

@[simp]
theorem univ_eq : (Finset.univ : Finset Colour) = {.R, .G, .B} := by rfl

@[simp]
theorem card_eq : Fintype.card Colour = 3 := by rfl

/-- Sum over all three colours in canonical $(R, G, B)$ order. -/
theorem sum_univ {α : Type*} [AddCommMonoid α] (F : Colour → α) :
    ∑ c : Colour, F c = F .R + F .G + F .B := by
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- Discrete `{0, 1}`-valued metric on `Colour`. -/
instance instMetricSpace : MetricSpace Colour where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_cases hxy : x = y
    · exact hxy
    · simp [hxy] at h

/-- `Colour` carries the discrete topology under its `{0, 1}`-valued metric. -/
instance instDiscreteTopology : DiscreteTopology Colour := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hball : Metric.ball x (1 / 2 : ℝ) = {x} := by
    ext y
    simp only [Metric.mem_ball, mem_singleton_iff, dist]
    split_ifs with h
    · simp [h]
    · constructor
      · intro hlt; linarith
      · intro hyx; exact absurd hyx h
  rw [← hball]
  exact Metric.isOpen_ball

/-- Discrete measurable space on `Colour`. -/
instance instMeasurableSpace : MeasurableSpace Colour := ⊤

/-- Every subset of `Colour` is measurable. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace Colour := ⟨fun _ ↦ trivial⟩

/-- The discrete measurable structure on `Colour` coincides with its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace Colour := by
  refine ⟨le_antisymm (fun s _ ↦ ?_) le_top⟩
  exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)

/-- `Colour` is complete under its discrete metric. -/
instance instCompleteSpace : CompleteSpace Colour := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_nhds.mpr fun U hU _ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hdist := hN n hn N le_rfl
  have heq : u n = u N := by
    by_contra hne
    simp [dist, hne] at hdist
    linarith
  exact heq ▸ hU

end Colour

/-- Predicate asserting that $(X, Y, Z)$ is a permutation of $(R, G, B)$, i.e., pairwise
distinct. -/
def IsColourPerm (X Y Z : Colour) : Prop :=
  X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z

theorem isColourPerm_def (X Y Z : Colour) :
    IsColourPerm X Y Z ↔ X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z := by
  rfl

@[simp, grind =]
theorem isColourPerm_iff {X Y Z : Colour} :
    IsColourPerm X Y Z ↔ X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z := by
  rfl

/-- $(R, G, B)$ is a valid permutation of the three colours. -/
theorem isColourPerm_rgb : IsColourPerm .R .G .B :=
  ⟨by decide, by decide, by decide⟩

/-- Reversing $(X, Y, Z)$ to $(Z, Y, X)$ preserves `IsColourPerm`. -/
theorem IsColourPerm.symm_left_right {X Y Z : Colour} (h : IsColourPerm X Y Z) :
    IsColourPerm Z Y X := by
  rw [isColourPerm_iff] at h ⊢
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-- Cyclically rotating $(X, Y, Z)$ to $(Y, Z, X)$ preserves `IsColourPerm`. -/
theorem IsColourPerm.rot_left {X Y Z : Colour} (h : IsColourPerm X Y Z) :
    IsColourPerm Y Z X := by
  rw [isColourPerm_iff] at h ⊢
  exact ⟨h.2.1, h.2.2.symm, h.1.symm⟩

/-- Cyclically rotating $(X, Y, Z)$ to $(Z, X, Y)$ preserves `IsColourPerm`. -/
theorem IsColourPerm.rot_right {X Y Z : Colour} (h : IsColourPerm X Y Z) :
    IsColourPerm Z X Y := by
  rw [isColourPerm_iff] at h ⊢
  exact ⟨h.2.2.symm, h.1, h.2.1.symm⟩

/-- Swapping the last two entries $(X, Y, Z) \mapsto (X, Z, Y)$ preserves `IsColourPerm`. -/
theorem IsColourPerm.swap_last {X Y Z : Colour} (h : IsColourPerm X Y Z) :
    IsColourPerm X Z Y := by
  rw [isColourPerm_iff] at h ⊢
  exact ⟨h.2.2, h.2.1.symm, h.1⟩

/-- Swapping the first two entries $(X, Y, Z) \mapsto (Y, X, Z)$ preserves `IsColourPerm`. -/
theorem IsColourPerm.swap_first {X Y Z : Colour} (h : IsColourPerm X Y Z) :
    IsColourPerm Y X Z := by
  rw [isColourPerm_iff] at h ⊢
  exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Every colour equals one of the entries of a colour permutation $(X, Y, Z)$. -/
theorem IsColourPerm.mem_three {X Y Z : Colour} (h : IsColourPerm X Y Z) (W : Colour) :
    W = X ∨ W = Y ∨ W = Z := by
  rw [isColourPerm_iff] at h
  rcases h with ⟨hXY, hYZ, hXZ⟩
  cases X <;> cases Y <;> cases Z <;> cases W <;> simp_all

/-- Two colour permutations sharing two entries in the same positions are equal. -/
theorem IsColourPerm.eq_of_eq {X Y Z X' Y' Z' : Colour}
    (h : IsColourPerm X Y Z) (h' : IsColourPerm X' Y' Z')
    (hX : X = X') (hY : Y = Y') : Z = Z' := by
  subst hX hY
  rcases h.mem_three Z' with rfl | rfl | rfl
  · exact absurd rfl h'.2.2
  · exact absurd rfl h'.2.1
  · rfl

/-- Summing a function over $(X, Y, Z)$ for a permutation of $(R, G, B)$ equals the sum over
`Colour`. -/
theorem IsColourPerm.sum_eq {α : Type*} [AddCommMonoid α] {X Y Z : Colour}
    (h : IsColourPerm X Y Z) (F : Colour → α) :
    F X + F Y + F Z = ∑ c : Colour, F c := by
  have hmem := h.mem_three
  rw [isColourPerm_iff] at h
  rcases h with ⟨hXY, hYZ, hXZ⟩
  have huniv : ({X, Y, Z} : Finset Colour) = Finset.univ := by
    ext W
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact hmem W
  rw [← huniv, Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]),
    Finset.sum_singleton, add_assoc]

/-! ### Interval notation helpers -/

/-- Closed $\varepsilon$-expansion
$I \pm \varepsilon := [\inf I - \varepsilon, \sup I + \varepsilon]$ of a bounded interval. -/
noncomputable def expandIcc (I : Set ℝ) (ε : ℝ) : Set ℝ :=
  Icc (sInf I - ε) (sSup I + ε)

theorem expandIcc_def (I : Set ℝ) (ε : ℝ) :
    expandIcc I ε = Icc (sInf I - ε) (sSup I + ε) := by
  rfl

@[simp]
theorem expandIcc_Icc {x y : ℝ} (hxy : x ≤ y) (ε : ℝ) :
    expandIcc (Icc x y) ε = Icc (x - ε) (y + ε) := by
  rw [expandIcc, csInf_Icc hxy, csSup_Icc hxy]

/-- Real Lebesgue measure $\lvert I \rvert = \lambda(I)$ of a subset $I \subseteq \mathbb{R}$. -/
noncomputable def intervalLength (I : Set ℝ) : ℝ :=
  volume.real I

theorem intervalLength_def (I : Set ℝ) : intervalLength I = volume.real I := by
  rfl

@[simp]
theorem intervalLength_Icc {x y : ℝ} (hxy : x ≤ y) :
    intervalLength (Icc x y) = y - x := by
  simp [intervalLength, Real.volume_real_Icc_of_le hxy]

/-! ### Colour measures on left and right halves and abelian squares -/

/-- Measure $X_{\mathrm{left}}(U, f) := \lambda(f^{-1}(X) \cap [m - \ell, m])$ of colour $X$ in the
left half of a closed interval $U = [m - \ell, m + \ell]$. -/
noncomputable def colourLeft (X : Colour) (U : Set ℝ) (f : ℝ → Colour) : ℝ :=
  volume.real (f ⁻¹' {X} ∩ Icc (sInf U) ((sInf U + sSup U) / 2))

theorem colourLeft_def (X : Colour) (U : Set ℝ) (f : ℝ → Colour) :
    colourLeft X U f = volume.real (f ⁻¹' {X} ∩ Icc (sInf U) ((sInf U + sSup U) / 2)) := by
  rfl

/-- Measure $X_{\mathrm{right}}(U, f) := \lambda(f^{-1}(X) \cap [m, m + \ell])$ of colour $X$ in
the right half of a closed interval $U = [m - \ell, m + \ell]$. -/
noncomputable def colourRight (X : Colour) (U : Set ℝ) (f : ℝ → Colour) : ℝ :=
  volume.real (f ⁻¹' {X} ∩ Icc ((sInf U + sSup U) / 2) (sSup U))

theorem colourRight_def (X : Colour) (U : Set ℝ) (f : ℝ → Colour) :
    colourRight X U f = volume.real (f ⁻¹' {X} ∩ Icc ((sInf U + sSup U) / 2) (sSup U)) := by
  rfl

@[simp]
theorem colourLeft_Icc {a b : ℝ} (hab : a ≤ b) (X : Colour) (f : ℝ → Colour) :
    colourLeft X (Icc a b) f = volume.real (f ⁻¹' {X} ∩ Icc a ((a + b) / 2)) := by
  rw [colourLeft, csInf_Icc hab, csSup_Icc hab]

@[simp]
theorem colourRight_Icc {a b : ℝ} (hab : a ≤ b) (X : Colour) (f : ℝ → Colour) :
    colourRight X (Icc a b) f = volume.real (f ⁻¹' {X} ∩ Icc ((a + b) / 2) b) := by
  rw [colourRight, csInf_Icc hab, csSup_Icc hab]

/-- Evaluation of `colourLeft` on an interval $[m - \ell, m + \ell]$ with $\ell \ge 0$. -/
theorem colourLeft_Icc_mid {m l : ℝ} (hl : 0 ≤ l) (X : Colour) (f : ℝ → Colour) :
    colourLeft X (Icc (m - l) (m + l)) f = volume.real (f ⁻¹' {X} ∩ Icc (m - l) m) := by
  rw [colourLeft_Icc (by linarith)]
  ring_nf

/-- Evaluation of `colourRight` on an interval $[m - \ell, m + \ell]$ with $\ell \ge 0$. -/
theorem colourRight_Icc_mid {m l : ℝ} (hl : 0 ≤ l) (X : Colour) (f : ℝ → Colour) :
    colourRight X (Icc (m - l) (m + l)) f = volume.real (f ⁻¹' {X} ∩ Icc m (m + l)) := by
  rw [colourRight_Icc (by linarith)]
  ring_nf

/-- Nonnegativity of `colourLeft`. -/
theorem colourLeft_nonneg (X : Colour) (U : Set ℝ) (f : ℝ → Colour) :
    0 ≤ colourLeft X U f :=
  measureReal_nonneg

/-- Nonnegativity of `colourRight`. -/
theorem colourRight_nonneg (X : Colour) (U : Set ℝ) (f : ℝ → Colour) :
    0 ≤ colourRight X U f :=
  measureReal_nonneg

/-- Almost-everywhere congruence of `colourLeft`. -/
theorem colourLeft_congr_ae {f g : ℝ → Colour} (hfg : f =ᵐ[volume] g) (X : Colour) (U : Set ℝ) :
    colourLeft X U f = colourLeft X U g := by
  rw [colourLeft, colourLeft]
  refine measureReal_congr ?_
  filter_upwards [hfg] with x hx
  simp [hx]

/-- Almost-everywhere congruence of `colourRight`. -/
theorem colourRight_congr_ae {f g : ℝ → Colour} (hfg : f =ᵐ[volume] g) (X : Colour) (U : Set ℝ) :
    colourRight X U f = colourRight X U g := by
  rw [colourRight, colourRight]
  refine measureReal_congr ?_
  filter_upwards [hfg] with x hx
  simp [hx]

/-- Piecewise `if`-combination of two Lebesgue measurable (`NullMeasurable _ volume`) colourings
across a measurable set is Lebesgue measurable. -/
theorem nullMeasurable_ite {p : ℝ → Prop} [DecidablePred p] {f g : ℝ → Colour}
    (hp : MeasurableSet {x | p x}) (hf : NullMeasurable f volume)
    (hg : NullMeasurable g volume) :
    NullMeasurable (fun x ↦ if p x then f x else g x) volume := by
  intro s _
  have hpre : (fun x ↦ if p x then f x else g x) ⁻¹' s =
      ({x | p x} ∩ f ⁻¹' s) ∪ ({x | p x}ᶜ ∩ g ⁻¹' s) := by
    ext x
    by_cases hpx : p x <;> simp [hpx]
  rw [hpre]
  exact (hp.nullMeasurableSet.inter (hf trivial)).union
    (hp.compl.nullMeasurableSet.inter (hg trivial))

private lemma sum_measureReal_preimage_inter {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_fin : volume s ≠ ⊤) {f : ℝ → Colour} (hf : NullMeasurable f volume) :
    ∑ c : Colour, volume.real (f ⁻¹' {c} ∩ s) = volume.real s := by
  have hdisj : Pairwise (AEDisjoint volume on fun c : Colour ↦ f ⁻¹' {c} ∩ s) := by
    intro c₁ c₂ hne
    exact (Disjoint.mono inf_le_left inf_le_left
      (disjoint_iff_inf_le.mpr fun x hx ↦ hne (hx.1.symm.trans hx.2))).aedisjoint
  have hmeas : ∀ c : Colour, NullMeasurableSet (f ⁻¹' {c} ∩ s) volume := fun c ↦
    (hf trivial).inter hs_meas.nullMeasurableSet
  have hfin : ∀ c : Colour, volume (f ⁻¹' {c} ∩ s) ≠ ⊤ := fun c ↦
    ne_top_of_le_ne_top hs_fin (measure_mono inter_subset_right)
  have hunion : (⋃ c : Colour, f ⁻¹' {c} ∩ s) = s := by
    ext x
    simp
  have hvol : volume s = ∑ c : Colour, volume (f ⁻¹' {c} ∩ s) := by
    conv_lhs => rw [← hunion]
    rw [measure_iUnion₀ hdisj hmeas, tsum_fintype]
  simp only [Measure.real, hvol, ENNReal.toReal_sum fun c _ ↦ hfin c]

/-- Equilibrium identity on the left half: for any Lebesgue measurable colouring $f$, the measures
of all three colours in $[m - \ell, m]$ sum to $\ell$. -/
theorem sum_colourLeft_Icc_mid {m l : ℝ} (hl : 0 ≤ l) {f : ℝ → Colour}
    (hf : NullMeasurable f volume) :
    ∑ X : Colour, colourLeft X (Icc (m - l) (m + l)) f = l := by
  simp_rw [colourLeft_Icc_mid hl]
  rw [sum_measureReal_preimage_inter measurableSet_Icc measure_Icc_lt_top.ne hf,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Equilibrium identity on the right half: for any Lebesgue measurable colouring $f$, the measures
of all three colours in $[m, m + \ell]$ sum to $\ell$. -/
theorem sum_colourRight_Icc_mid {m l : ℝ} (hl : 0 ≤ l) {f : ℝ → Colour}
    (hf : NullMeasurable f volume) :
    ∑ X : Colour, colourRight X (Icc (m - l) (m + l)) f = l := by
  simp_rw [colourRight_Icc_mid hl]
  rw [sum_measureReal_preimage_inter measurableSet_Icc measure_Icc_lt_top.ne hf,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- A subset $U \subseteq \mathbb{R}$ is a continuous abelian square for $f$ if
$U = [m - \ell, m + \ell]$ for some $m \in \mathbb{R}$ and $\ell > 0$ such that every colour has
equal Lebesgue measure in $[m - \ell, m]$ and in $[m, m + \ell]$. -/
def IsAbelianSquare (f : ℝ → Colour) (U : Set ℝ) : Prop :=
  ∃ m l : ℝ, 0 < l ∧ U = Icc (m - l) (m + l) ∧
    ∀ X : Colour, volume (f ⁻¹' {X} ∩ Icc (m - l) m) = volume (f ⁻¹' {X} ∩ Icc m (m + l))

theorem isAbelianSquare_def (f : ℝ → Colour) (U : Set ℝ) :
    IsAbelianSquare f U ↔
      ∃ m l : ℝ, 0 < l ∧ U = Icc (m - l) (m + l) ∧
        ∀ X : Colour, volume (f ⁻¹' {X} ∩ Icc (m - l) m) = volume (f ⁻¹' {X} ∩ Icc m (m + l)) := by
  rfl

/-- Characterisation of `IsAbelianSquare` on $U = [m - \ell, m + \ell]$ ($\ell > 0$) via
`colourLeft` and `colourRight`. -/
theorem isAbelianSquare_Icc_mid_iff {m l : ℝ} (hl : 0 < l) (f : ℝ → Colour) :
    IsAbelianSquare f (Icc (m - l) (m + l)) ↔
      ∀ X : Colour, colourLeft X (Icc (m - l) (m + l)) f =
        colourRight X (Icc (m - l) (m + l)) f := by
  constructor
  · rintro ⟨m', l', hl', hU, hvol⟩ X
    have hinf := congrArg sInf hU
    have hsup := congrArg sSup hU
    rw [csInf_Icc (by linarith), csInf_Icc (by linarith)] at hinf
    rw [csSup_Icc (by linarith), csSup_Icc (by linarith)] at hsup
    have hm : m = m' := by linarith
    have hll : l = l' := by linarith
    subst hm hll
    rw [colourLeft_Icc_mid hl.le, colourRight_Icc_mid hl.le]
    simp only [Measure.real, hvol X]
  · intro h
    refine ⟨m, l, hl, rfl, fun X ↦ ?_⟩
    have hX := h X
    rw [colourLeft_Icc_mid hl.le, colourRight_Icc_mid hl.le] at hX
    have hfinL : volume (f ⁻¹' {X} ∩ Icc (m - l) m) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
    have hfinR : volume (f ⁻¹' {X} ∩ Icc m (m + l)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
    exact (ENNReal.toReal_eq_toReal_iff' hfinL hfinR).mp hX

/-- Extracting the midpoint and positive half-length of an abelian square, together with equality
of `colourLeft` and `colourRight`. -/
theorem IsAbelianSquare.exists_mid_len {f : ℝ → Colour} {U : Set ℝ} (hU : IsAbelianSquare f U) :
    ∃ m l : ℝ, 0 < l ∧ U = Icc (m - l) (m + l) ∧
      ∀ X : Colour, colourLeft X U f = colourRight X U f := by
  rcases hU with ⟨m, l, hl, rfl, hvol⟩
  refine ⟨m, l, hl, rfl, (isAbelianSquare_Icc_mid_iff hl f).mp ⟨m, l, hl, rfl, hvol⟩⟩

/-- Every abelian square has strictly positive Lebesgue measure $2\ell > 0$. -/
theorem IsAbelianSquare.intervalLength_pos {f : ℝ → Colour} {U : Set ℝ}
    (hU : IsAbelianSquare f U) : 0 < intervalLength U := by
  rcases hU with ⟨m, l, hl, rfl, -⟩
  rw [intervalLength_Icc (by linarith)]
  linarith

/-- Almost-everywhere equivalent colourings have the exact same abelian squares. -/
theorem isAbelianSquare_congr_ae {f g : ℝ → Colour} (hfg : f =ᵐ[volume] g) (U : Set ℝ) :
    IsAbelianSquare f U ↔ IsAbelianSquare g U := by
  refine exists_congr fun m ↦ exists_congr fun l ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun X ↦ ?_
  have hL : volume (f ⁻¹' {X} ∩ Icc (m - l) m) = volume (g ⁻¹' {X} ∩ Icc (m - l) m) := by
    refine measure_congr ?_
    filter_upwards [hfg] with x hx
    simp [hx]
  have hR : volume (f ⁻¹' {X} ∩ Icc m (m + l)) = volume (g ⁻¹' {X} ∩ Icc m (m + l)) := by
    refine measure_congr ?_
    filter_upwards [hfg] with x hx
    simp [hx]
  rw [hL, hR]

/-- A colouring $f : \mathbb{R} \to \{R, G, B\}$ avoids abelian squares on all of $\mathbb{R}$ if
no subset $U \subseteq \mathbb{R}$ is an abelian square for $f$. -/
def AvoidsAbelianSquares (f : ℝ → Colour) : Prop :=
  ∀ U : Set ℝ, ¬ IsAbelianSquare f U

theorem avoidsAbelianSquares_def (f : ℝ → Colour) :
    AvoidsAbelianSquares f ↔ ∀ U : Set ℝ, ¬ IsAbelianSquare f U := by
  rfl

/-- Unfolded midpoint-and-half-length characterisation of `AvoidsAbelianSquares`. -/
theorem avoidsAbelianSquares_iff_forall_mid_len (f : ℝ → Colour) :
    AvoidsAbelianSquares f ↔
      ∀ m l : ℝ, 0 < l →
        ∃ X : Colour, volume (f ⁻¹' {X} ∩ Icc (m - l) m) ≠ volume (f ⁻¹' {X} ∩ Icc m (m + l)) := by
  simp only [AvoidsAbelianSquares, IsAbelianSquare]
  constructor
  · intro h m l hl
    by_contra hnot
    push Not at hnot
    exact h (Icc (m - l) (m + l)) ⟨m, l, hl, rfl, hnot⟩
  · rintro h U ⟨m, l, hl, rfl, heq⟩
    obtain ⟨X, hX⟩ := h m l hl
    exact hX (heq X)

/-- A colouring $f$ avoids abelian squares in a subset $s \subseteq \mathbb{R}$ if no subset
$U \subseteq s$ is an abelian square for $f$. -/
def AvoidsAbelianSquaresOn (s : Set ℝ) (f : ℝ → Colour) : Prop :=
  ∀ U : Set ℝ, U ⊆ s → ¬ IsAbelianSquare f U

theorem avoidsAbelianSquaresOn_def (s : Set ℝ) (f : ℝ → Colour) :
    AvoidsAbelianSquaresOn s f ↔ ∀ U : Set ℝ, U ⊆ s → ¬ IsAbelianSquare f U := by
  rfl

theorem avoidsAbelianSquares_congr_ae {f g : ℝ → Colour} (hfg : f =ᵐ[volume] g) :
    AvoidsAbelianSquares f ↔ AvoidsAbelianSquares g :=
  forall_congr' fun U ↦ not_congr (isAbelianSquare_congr_ae hfg U)

theorem avoidsAbelianSquaresOn_congr_ae {s : Set ℝ} {f g : ℝ → Colour} (hfg : f =ᵐ[volume] g) :
    AvoidsAbelianSquaresOn s f ↔ AvoidsAbelianSquaresOn s g :=
  forall_congr' fun U ↦ imp_congr_right fun _ ↦ not_congr (isAbelianSquare_congr_ae hfg U)

/-! ### Disagreement distances $d_I$, $d_{\mathbb{R}}$, $d^{(n)}$, $d$ and imbalance bounds -/

/-- Disagreement measure $d_I(f, g) := \lambda(\{x \in I : f(x) \ne g(x)\})$ on $I \subseteq
\mathbb{R}$, valued in $[0, \infty]$. -/
noncomputable def distSet (I : Set ℝ) (f g : ℝ → Colour) : ℝ≥0∞ :=
  volume {x ∈ I | f x ≠ g x}

theorem distSet_def (I : Set ℝ) (f g : ℝ → Colour) :
    distSet I f g = volume {x ∈ I | f x ≠ g x} := by
  rfl

/-- Global disagreement measure $d_{\mathbb{R}}(f, g) := \lambda(\{x \in \mathbb{R} : f(x) \ne
g(x)\})$, valued in $[0, \infty]$. -/
noncomputable def distReal (f g : ℝ → Colour) : ℝ≥0∞ :=
  distSet univ f g

theorem distReal_def (f g : ℝ → Colour) : distReal f g = volume {x | f x ≠ g x} := by
  simp [distReal, distSet]

@[simp]
theorem distSet_self (I : Set ℝ) (f : ℝ → Colour) : distSet I f f = 0 := by
  simp [distSet]

theorem distSet_comm (I : Set ℝ) (f g : ℝ → Colour) : distSet I f g = distSet I g f := by
  simp only [distSet, ne_comm]

theorem distSet_mono {I J : Set ℝ} (hIJ : I ⊆ J) (f g : ℝ → Colour) :
    distSet I f g ≤ distSet J f g :=
  measure_mono fun _ hx ↦ ⟨hIJ hx.1, hx.2⟩

theorem distSet_le_distReal (I : Set ℝ) (f g : ℝ → Colour) :
    distSet I f g ≤ distReal f g :=
  distSet_mono (subset_univ I) f g

theorem distSet_le_volume (I : Set ℝ) (f g : ℝ → Colour) :
    distSet I f g ≤ volume I :=
  measure_mono fun _ hx ↦ hx.1

theorem distSet_triangle (I : Set ℝ) (f g h : ℝ → Colour) :
    distSet I f h ≤ distSet I f g + distSet I g h := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro x ⟨hxI, hfh⟩
  by_cases hfg : f x = g x
  · exact Or.inr ⟨hxI, hfg ▸ hfh⟩
  · exact Or.inl ⟨hxI, hfg⟩

theorem distSet_congr_ae (I : Set ℝ) {f₁ f₂ g₁ g₂ : ℝ → Colour}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    distSet I f₁ g₁ = distSet I f₂ g₂ := by
  refine measure_congr ?_
  filter_upwards [hf, hg] with x hfx hgx
  simp [hfx, hgx]

@[simp]
theorem distReal_self (f : ℝ → Colour) : distReal f f = 0 :=
  distSet_self univ f

theorem distReal_comm (f g : ℝ → Colour) : distReal f g = distReal g f :=
  distSet_comm univ f g

theorem distReal_triangle (f g h : ℝ → Colour) :
    distReal f h ≤ distReal f g + distReal g h :=
  distSet_triangle univ f g h

private lemma abs_measureReal_preimage_sub_le {s : Set ℝ}
    (hs_fin : volume s ≠ ⊤) (f g : ℝ → Colour) (X : Colour) :
    |volume.real (f ⁻¹' {X} ∩ s) - volume.real (g ⁻¹' {X} ∩ s)| ≤ (distSet s f g).toReal := by
  have hfin_d : distSet s f g ≠ ⊤ :=
    ne_top_of_le_ne_top hs_fin (distSet_le_volume s f g)
  have hsub1 : f ⁻¹' {X} ∩ s ⊆ (g ⁻¹' {X} ∩ s) ∪ {x ∈ s | f x ≠ g x} := by
    rintro x ⟨hfx, hxs⟩
    by_cases hgx : g x = X
    · exact Or.inl ⟨hgx, hxs⟩
    · exact Or.inr ⟨hxs, by simpa [mem_preimage, mem_singleton_iff.mp hfx] using Ne.symm hgx⟩
  have hsub2 : g ⁻¹' {X} ∩ s ⊆ (f ⁻¹' {X} ∩ s) ∪ {x ∈ s | f x ≠ g x} := by
    rintro x ⟨hgx, hxs⟩
    by_cases hfx : f x = X
    · exact Or.inl ⟨hfx, hxs⟩
    · exact Or.inr ⟨hxs, by simpa [mem_preimage, mem_singleton_iff.mp hgx] using hfx⟩
  have hfin_f : volume (f ⁻¹' {X} ∩ s) ≠ ⊤ :=
    ne_top_of_le_ne_top hs_fin (measure_mono inter_subset_right)
  have hfin_g : volume (g ⁻¹' {X} ∩ s) ≠ ⊤ :=
    ne_top_of_le_ne_top hs_fin (measure_mono inter_subset_right)
  have hle1 : volume.real (f ⁻¹' {X} ∩ s) ≤
      volume.real (g ⁻¹' {X} ∩ s) + (distSet s f g).toReal := by
    have hv : volume (f ⁻¹' {X} ∩ s) ≤ volume (g ⁻¹' {X} ∩ s) + distSet s f g :=
      (measure_mono hsub1).trans (measure_union_le _ _)
    have := (ENNReal.toReal_le_toReal hfin_f (ENNReal.add_ne_top.mpr ⟨hfin_g, hfin_d⟩)).mpr hv
    simpa [Measure.real, ENNReal.toReal_add hfin_g hfin_d] using this
  have hle2 : volume.real (g ⁻¹' {X} ∩ s) ≤
      volume.real (f ⁻¹' {X} ∩ s) + (distSet s f g).toReal := by
    have hv : volume (g ⁻¹' {X} ∩ s) ≤ volume (f ⁻¹' {X} ∩ s) + distSet s f g :=
      (measure_mono hsub2).trans (measure_union_le _ _)
    have := (ENNReal.toReal_le_toReal hfin_g (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_d⟩)).mpr hv
    simpa [Measure.real, ENNReal.toReal_add hfin_f hfin_d] using this
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Disjoint-halves perturbation bound: on $U = [m - \ell, m + \ell]$ ($\ell \ge 0$), the change in
$X_{\mathrm{right}}(U, \cdot) - X_{\mathrm{left}}(U, \cdot)$ between two Lebesgue measurable
colourings $f$ and $g$ is at most $d_U(f, g)$ (with factor $1$, since $[m - \ell, m]$ and
$[m, m + \ell]$ overlap only at $\{m\}$). -/
theorem abs_colourRight_sub_colourLeft_sub_le {m l : ℝ} (hl : 0 ≤ l)
    {f g : ℝ → Colour} (hf : NullMeasurable f volume) (hg : NullMeasurable g volume)
    (X : Colour) :
    |(colourRight X (Icc (m - l) (m + l)) f - colourLeft X (Icc (m - l) (m + l)) f) -
      (colourRight X (Icc (m - l) (m + l)) g - colourLeft X (Icc (m - l) (m + l)) g)| ≤
      (distSet (Icc (m - l) (m + l)) f g).toReal := by
  set U := Icc (m - l) (m + l)
  set L := Icc (m - l) m
  set R := Icc m (m + l)
  have hL := abs_measureReal_preimage_sub_le measure_Icc_lt_top.ne f g X (s := L)
  have hR := abs_measureReal_preimage_sub_le measure_Icc_lt_top.ne f g X (s := R)
  rw [colourLeft_Icc_mid hl, colourRight_Icc_mid hl, colourLeft_Icc_mid hl, colourRight_Icc_mid hl]
  have hmeas_diff : NullMeasurableSet {x : ℝ | f x ≠ g x} volume := by
    have hEq : {x : ℝ | f x ≠ g x} = ⋃ c : Colour, f ⁻¹' {c} ∩ (g ⁻¹' {c})ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
        mem_compl_iff]
      exact ⟨fun h ↦ ⟨f x, rfl, fun hgx ↦ h hgx.symm⟩, fun ⟨_, h1, h2⟩ ↦ by rwa [h1, ne_comm]⟩
    rw [hEq]
    exact NullMeasurableSet.iUnion fun c ↦ (hf trivial).inter (hg trivial).compl
  have haedisj : AEDisjoint volume ({x ∈ L | f x ≠ g x}) ({x ∈ R | f x ≠ g x}) := by
    have hsub : {x ∈ L | f x ≠ g x} ∩ {x ∈ R | f x ≠ g x} ⊆ {m} := by
      rintro x ⟨⟨hxL, -⟩, ⟨hxR, -⟩⟩
      exact mem_singleton_iff.mpr (le_antisymm hxL.2 hxR.1)
    exact measure_mono_null hsub Real.volume_singleton
  have hunion : {x ∈ L | f x ≠ g x} ∪ {x ∈ R | f x ≠ g x} = {x ∈ U | f x ≠ g x} := by
    ext x
    simp only [mem_union, L, R, U, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro (⟨⟨h1, h2⟩, hne⟩ | ⟨⟨h1, h2⟩, hne⟩)
      · exact ⟨⟨h1, by linarith⟩, hne⟩
      · exact ⟨⟨by linarith, h2⟩, hne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases le_total x m with hxm | hmx
      · exact Or.inl ⟨⟨h1, hxm⟩, hne⟩
      · exact Or.inr ⟨⟨hmx, h2⟩, hne⟩
  have hsum : (distSet L f g).toReal + (distSet R f g).toReal = (distSet U f g).toReal := by
    have hvol : distSet U f g = distSet L f g + distSet R f g := by
      simp only [distSet, ← hunion]
      exact measure_union₀ (measurableSet_Icc.nullMeasurableSet.inter hmeas_diff) haedisj
    have hfinL : distSet L f g ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume L f g)
    have hfinR : distSet R f g ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume R f g)
    rw [hvol, ENNReal.toReal_add hfinL hfinR]
  have htri : |(volume.real (f ⁻¹' {X} ∩ R) - volume.real (f ⁻¹' {X} ∩ L)) -
      (volume.real (g ⁻¹' {X} ∩ R) - volume.real (g ⁻¹' {X} ∩ L))| ≤
      |volume.real (f ⁻¹' {X} ∩ R) - volume.real (g ⁻¹' {X} ∩ R)| +
      |volume.real (f ⁻¹' {X} ∩ L) - volume.real (g ⁻¹' {X} ∩ L)| := by
    have heq : (volume.real (f ⁻¹' {X} ∩ R) - volume.real (f ⁻¹' {X} ∩ L)) -
        (volume.real (g ⁻¹' {X} ∩ R) - volume.real (g ⁻¹' {X} ∩ L)) =
        (volume.real (f ⁻¹' {X} ∩ R) - volume.real (g ⁻¹' {X} ∩ R)) -
        (volume.real (f ⁻¹' {X} ∩ L) - volume.real (g ⁻¹' {X} ∩ L)) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- Imbalance criterion for refuting abelian squares: if $h, g$ are Lebesgue measurable,
$d_s(h, g) \le \varepsilon$, $U \subseteq s$, and
$|X_{\mathrm{left}}(U, g) - X_{\mathrm{right}}(U, g)| > \varepsilon$ for some colour $X$,
then $U$ is not an abelian square for $h$. -/
theorem not_isAbelianSquare_of_imbalance {s U : Set ℝ} {h g : ℝ → Colour} {ε : ℝ} {X : Colour}
    (hh : NullMeasurable h volume) (hg : NullMeasurable g volume) (hUs : U ⊆ s)
    (hdist : (distSet s h g : EReal) ≤ (ε : EReal))
    (himb : ε < |colourLeft X U g - colourRight X U g|) :
    ¬ IsAbelianSquare h U := by
  intro hsq
  obtain ⟨m, l, hl, rfl, heq⟩ := hsq.exists_mid_len
  have hε_nonneg : 0 ≤ ε :=
    EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg _).trans hdist)
  have hUdist_le : distSet (Icc (m - l) (m + l)) h g ≤ ENNReal.ofReal ε := by
    have h1 : (distSet (Icc (m - l) (m + l)) h g : EReal) ≤ (ε : EReal) :=
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (distSet_mono hUs h g)).trans hdist
    have h2 : (ε : EReal) = (ENNReal.ofReal ε : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hε_nonneg]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (h1.trans_eq h2)
  have htoReal_le : (distSet (Icc (m - l) (m + l)) h g).toReal ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUdist_le
    rwa [ENNReal.toReal_ofReal hε_nonneg] at this
  have hpert := abs_colourRight_sub_colourLeft_sub_le (m := m) hl.le hh hg X
  have heq' : colourRight X (Icc (m - l) (m + l)) h - colourLeft X (Icc (m - l) (m + l)) h = 0 :=
    sub_eq_zero.mpr (heq X).symm
  rw [heq', zero_sub, abs_neg, abs_sub_comm] at hpert
  linarith

end Papers.arxiv_2610_28376
