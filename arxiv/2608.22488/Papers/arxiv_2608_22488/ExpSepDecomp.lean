module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_22488.BallVolume

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Time Separating Decomposition in $\ell_2^d$ (Section 3, Theorem 3.1)

Unconditional formalization of Theorem 3.1 (`thm:exp-sep-decom`, `main.tex:1051-1059`, citing
Andoni–Indyk FOCS 2006 Section 3) under standard Lean axioms via periodic Euclidean ball carving on
the torus $[0, 2\Delta)^d$.

## Main definitions

- `torusUniform1`, `torusUniform`, `torusPiMeasure`: uniform probability measure on the torus
  $[0, W)^d$ and its $U$-fold i.i.d. product measure.
- `nearestShift`, `nearestDiff`: lattice-periodicity representatives modulo $W \mathbb{Z}^d$.
- `expSepNumBalls`: ball count $U = \lceil (2\sqrt{d})^d \cdot (c + 1) \ln n \rceil$.
- `expSepDecomAlg`: Las Vegas periodic ball-carving algorithm returning `Option (MetricPartition)`
  paired with its real-RAM step count.

## Main results

- `thm_exp_sep_decom`: Theorem 3.1 (`thm:exp-sep-decom`, `main.tex:1051-1059`), proving that
  `expSepDecomAlg` is a Las Vegas $(11\sqrt{d}, \Delta)$-separating decomposition with failure
  probability at most $n^{-c}$ and real-RAM time $\tilde{O}(n \cdot 2^{d \log d})$.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Uniform measure on the torus $[0, W)^d$ and periodic lattice shift -/

/-- Uniform probability measure on $[0, W) \subseteq \mathbb{R}$. -/
noncomputable def torusUniform1 (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal W)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) W)

/-- Uniform probability measure on $[-W/2, W/2) \subseteq \mathbb{R}$. -/
noncomputable def torusUniformSym1 (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal W)⁻¹ • volume.restrict (Set.Ico (-(W / 2)) (W / 2))

/-- Uniform probability measure on $[0, W)^d$. -/
noncomputable def torusUniform (d : ℕ) (W : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => torusUniform1 W)

/-- Uniform probability measure on $[-W/2, W/2)^d$. -/
noncomputable def torusUniformSym (d : ℕ) (W : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => torusUniformSym1 W)

/-- Product probability measure of `U` i.i.d. uniform centers in $[0, W)^d$. -/
noncomputable def torusPiMeasure (d U : ℕ) (W : ℝ) : Measure (Fin U → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin U => torusUniform d W)

/-- Public definitional expansion of `torusPiMeasure` as a `Measure.pi`. -/
theorem torusPiMeasure_eq_pi (d U : ℕ) (W : ℝ) :
    torusPiMeasure d U W = Measure.pi (fun _ : Fin U => torusUniform d W) := by
  unfold torusPiMeasure; rfl

theorem isProbabilityMeasure_torusUniform1 {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (torusUniform1 W) := by
  refine ⟨?_⟩
  simp only [torusUniform1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hW).ne' ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_torusUniformSym1 {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (torusUniformSym1 W) := by
  refine ⟨?_⟩
  simp only [torusUniformSym1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ico]
  rw [show W / 2 - -(W / 2) = W by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hW).ne' ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_torusUniform (d : ℕ) {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (torusUniform d W) := by
  have := isProbabilityMeasure_torusUniform1 hW
  unfold torusUniform
  infer_instance

theorem isProbabilityMeasure_torusUniformSym (d : ℕ) {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (torusUniformSym d W) := by
  have := isProbabilityMeasure_torusUniformSym1 hW
  unfold torusUniformSym
  infer_instance

theorem isProbabilityMeasure_torusPiMeasure (d U : ℕ) {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (torusPiMeasure d U W) := by
  have := isProbabilityMeasure_torusUniform d hW
  unfold torusPiMeasure
  infer_instance

/-- 1D nearest lattice shift $k = \lfloor (a - u) / W + 1/2 \rfloor \in \mathbb{Z}$. -/
noncomputable def nearestShift1 (W a u : ℝ) : ℤ :=
  ⌊(a - u) / W + 1 / 2⌋

/-- 1D periodic difference $a - u - W k \in [-W/2, W/2)$. -/
noncomputable def nearestDiff1 (W a u : ℝ) : ℝ :=
  a - u - W * (nearestShift1 W a u : ℝ)

/-- Coordinatewise nearest lattice shift $k(x, u) \in \mathbb{Z}^d$. -/
noncomputable def nearestShift {d : ℕ} (W : ℝ) (x : L2 d) (u : Fin d → ℝ) : Fin d → ℤ :=
  fun i => nearestShift1 W (x i) (u i)

/-- Coordinatewise periodic difference $x - (u + W \cdot k(x, u)) \in [-W/2, W/2)^d$. -/
noncomputable def nearestDiff {d : ℕ} (W : ℝ) (x : L2 d) (u : Fin d → ℝ) : L2 d :=
  WithLp.toLp 2 (fun i => nearestDiff1 W (x i) (u i))

theorem measurable_nearestShift1 (W a : ℝ) : Measurable (nearestShift1 W a) := by
  unfold nearestShift1
  have h1 : Measurable (fun u : ℝ => (a - u) / W + 1 / 2) :=
    ((measurable_const.sub measurable_id).div_const W).add measurable_const
  exact Int.floor_mono.measurable.comp h1

theorem measurable_nearestDiff1 (W a : ℝ) : Measurable (nearestDiff1 W a) := by
  unfold nearestDiff1
  have hcast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_from_top
  exact (measurable_const.sub measurable_id).sub
    (measurable_const.mul (hcast.comp (measurable_nearestShift1 W a)))

theorem measurable_nearestDiff {d : ℕ} (W : ℝ) (x : L2 d) :
    Measurable (nearestDiff W x) := by
  unfold nearestDiff
  have hpi : Measurable (fun u : Fin d → ℝ => fun i : Fin d => nearestDiff1 W (x i) (u i)) :=
    Measurable.of_eval (fun i => (measurable_nearestDiff1 W (x i)).comp (measurable_pi_apply i))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hpi

theorem nearestDiff1_mem_Ico {W : ℝ} (hW : 0 < W) (a u : ℝ) :
    nearestDiff1 W a u ∈ Set.Ico (-(W / 2)) (W / 2) := by
  unfold nearestDiff1 nearestShift1
  set t := (a - u) / W + 1 / 2
  have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hmul1 : W * (⌊t⌋ : ℝ) ≤ W * t := mul_le_mul_of_nonneg_left h1 hW.le
  have hmul2 : W * t < W * ((⌊t⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hW
  have hWt : W * t = a - u + W / 2 := by simp only [t]; field_simp [hW.ne']
  rw [hWt] at hmul1 hmul2
  exact ⟨by linarith, by linarith⟩

theorem nearestShift1_eq_of_mem_Ico {W a u : ℝ} {k : ℤ} (hW : 0 < W)
    (hlo : -(W / 2) ≤ a - u - W * (k : ℝ)) (hhi : a - u - W * (k : ℝ) < W / 2) :
    nearestShift1 W a u = k := by
  unfold nearestShift1
  rw [Int.floor_eq_iff]
  have h1 : W * (k : ℝ) ≤ a - u + W / 2 := by linarith
  have h2 : a - u + W / 2 < W * ((k : ℝ) + 1) := by linarith
  constructor
  · have := (le_div_iff₀ hW).2 (by linarith : (k : ℝ) * W ≤ a - u + W / 2)
    have heq : (a - u + W / 2) / W = (a - u) / W + 1 / 2 := by field_simp [hW.ne']
    linarith
  · have := (div_lt_iff₀ hW).2 (by linarith : a - u + W / 2 < ((k : ℝ) + 1) * W)
    have heq : (a - u + W / 2) / W = (a - u) / W + 1 / 2 := by field_simp [hW.ne']
    linarith

/-- 1D torus shift `u ↦ nearestDiff1 W a u` preserves uniform measure from $[0, W)$ to
$[-W/2, W/2)$. -/
theorem measurePreserving_nearestDiff1 {W : ℝ} (hW : 0 < W) (a : ℝ) :
    MeasurePreserving (nearestDiff1 W a) (torusUniform1 W) (torusUniformSym1 W) := by
  refine ⟨measurable_nearestDiff1 W a, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_nearestDiff1 W a) hS]
  simp only [torusUniform1, torusUniformSym1, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hS.preimage (measurable_nearestDiff1 W a)),
    Measure.restrict_apply hS]
  congr 1
  set k0 : ℤ := ⌊(a + W / 2) / W⌋
  set c : ℝ := (a + W / 2) - W * (k0 : ℝ)
  have hc_def : c = a + W / 2 - W * (k0 : ℝ) := rfl
  have hc0 : 0 ≤ c := by
    have h1 : (k0 : ℝ) ≤ (a + W / 2) / W := Int.floor_le _
    have h2 : W * (k0 : ℝ) ≤ a + W / 2 := by
      have := (le_div_iff₀ hW).1 h1; linarith
    linarith
  have hcW : c < W := by
    have h1 : (a + W / 2) / W < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : a + W / 2 < W * ((k0 : ℝ) + 1) := by
      have := (div_lt_iff₀ hW).1 h1; linarith
    linarith
  have hpiece1 : ∀ u ∈ Set.Icc (0 : ℝ) c, nearestDiff1 W a u = (c - W / 2) - u := by
    intro u hu
    have hk : nearestShift1 W a u = k0 := by
      apply nearestShift1_eq_of_mem_Ico hW
      · linarith [hu.2, hc_def]
      · linarith [hu.1, hcW, hc_def]
    unfold nearestDiff1
    rw [hk]
    linarith [hc_def]
  have hpiece2 : ∀ u ∈ Set.Ioo c W, nearestDiff1 W a u = (c + W / 2) - u := by
    intro u hu
    have hk : nearestShift1 W a u = k0 - 1 := by
      apply nearestShift1_eq_of_mem_Ico hW
      · push_cast; linarith [hu.2, hc0, hc_def]
      · push_cast; linarith [hu.1, hc_def]
    unfold nearestDiff1
    rw [hk]
    push_cast
    linarith [hc_def]
  have hsplit_dom : Set.Ico (0 : ℝ) W = Set.Icc 0 c ∪ Set.Ioo c W := by
    ext u
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases huc : u ≤ c
      · exact Or.inl ⟨h1, huc⟩
      · exact Or.inr ⟨lt_of_not_ge huc, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_le_of_lt h2 hcW⟩
      · exact ⟨hc0.trans h1.le, h2⟩
  have hsplit_rng : Set.Ico (-(W / 2)) (W / 2) =
      Set.Icc (-(W / 2)) (c - W / 2) ∪ Set.Ioo (c - W / 2) (W / 2) := by
    ext v
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hv : v ≤ c - W / 2
      · exact Or.inl ⟨h1, hv⟩
      · exact Or.inr ⟨lt_of_not_ge hv, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  have hdisj_dom : Disjoint (Set.Icc (0 : ℝ) c) (Set.Ioo c W) := by
    rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
  have hdisj_rng : Disjoint (Set.Icc (-(W / 2)) (c - W / 2)) (Set.Ioo (c - W / 2) (W / 2)) := by
    rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
  have hsub_mp : ∀ b : ℝ, MeasurePreserving (fun u : ℝ => b - u) volume volume := fun b => by
    have h1 := measurePreserving_add_left (volume : Measure ℝ) b
    have h2 : MeasurePreserving (fun u : ℝ => -u) (volume : Measure ℝ) volume :=
      ⟨measurable_neg, by
        have hm := Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
        simpa [show ((-1 : ℝ) * ·) = (fun u : ℝ => -u) by ext u; ring] using hm⟩
    simpa only [Function.comp_def, sub_eq_add_neg] using h1.comp h2
  have hm1 : volume (nearestDiff1 W a ⁻¹' S ∩ Set.Icc 0 c) =
      volume (S ∩ Set.Icc (-(W / 2)) (c - W / 2)) := by
    have hmp := hsub_mp (c - W / 2)
    have hpre : (fun u : ℝ => (c - W / 2) - u) ⁻¹' (S ∩ Set.Icc (-(W / 2)) (c - W / 2)) =
        nearestDiff1 W a ⁻¹' S ∩ Set.Icc 0 c := by
      ext u
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro ⟨hS', hlo, hhi⟩
        have hu : u ∈ Set.Icc 0 c := ⟨by linarith, by linarith⟩
        rw [← hpiece1 u hu] at hS'
        exact ⟨hS', hu⟩
      · rintro ⟨hS', hu⟩
        rw [hpiece1 u hu] at hS'
        exact ⟨hS', by linarith [hu.2], by linarith [hu.1]⟩
    rw [← hpre, hmp.measure_preimage (hS.inter measurableSet_Icc).nullMeasurableSet]
  have hm2 : volume (nearestDiff1 W a ⁻¹' S ∩ Set.Ioo c W) =
      volume (S ∩ Set.Ioo (c - W / 2) (W / 2)) := by
    have hmp := hsub_mp (c + W / 2)
    have hpre : (fun u : ℝ => (c + W / 2) - u) ⁻¹' (S ∩ Set.Ioo (c - W / 2) (W / 2)) =
        nearestDiff1 W a ⁻¹' S ∩ Set.Ioo c W := by
      ext u
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨hS', hlo, hhi⟩
        have hu : u ∈ Set.Ioo c W := ⟨by linarith, by linarith⟩
        rw [← hpiece2 u hu] at hS'
        exact ⟨hS', hu⟩
      · rintro ⟨hS', hu⟩
        rw [hpiece2 u hu] at hS'
        exact ⟨hS', by linarith [hu.2], by linarith [hu.1]⟩
    rw [← hpre, hmp.measure_preimage (hS.inter measurableSet_Ioo).nullMeasurableSet]
  rw [hsplit_dom, Set.inter_union_distrib_left,
    measure_union (hdisj_dom.mono Set.inter_subset_right Set.inter_subset_right)
      ((hS.preimage (measurable_nearestDiff1 W a)).inter measurableSet_Ioo),
    hm1, hm2,
    hsplit_rng, Set.inter_union_distrib_left,
    measure_union (hdisj_rng.mono Set.inter_subset_right Set.inter_subset_right)
      (hS.inter measurableSet_Ioo)]

/-- `torusUniformSym d W` equals `(ENNReal.ofReal W)⁻¹ ^ d` times Lebesgue volume restricted to
$[-W/2, W/2)^d$. -/
theorem torusUniformSym_eq_smul_restrict (d : ℕ) {W : ℝ} (hW : 0 < W) :
    torusUniformSym d W =
      ((ENNReal.ofReal W)⁻¹ ^ d) •
        (volume : Measure (Fin d → ℝ)).restrict
          (Set.univ.pi (fun _ : Fin d => Set.Ico (-(W / 2)) (W / 2))) := by
  have := isProbabilityMeasure_torusUniformSym1 hW
  unfold torusUniformSym
  refine Measure.pi_eq (μ := fun _ : Fin d => torusUniformSym1 W) (fun s hs => ?_)
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin d => Set.Ico (-(W / 2)) (W / 2)) =
      Set.univ.pi (fun i : Fin d => s i ∩ Set.Ico (-(W / 2)) (W / 2)) := by
    ext u; simp [Set.mem_pi, forall_and]
  rw [hinter, volume_pi_pi]
  simp only [torusUniformSym1, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For any measurable $S \subseteq \ell_2^d$ contained in $[-W/2, W/2)^d$, the probability that
`nearestDiff W x u ∈ S` under $u \sim \mathrm{Unif}([0, W)^d)$ equals $\mathrm{vol}(S) / W^d$. -/
theorem torusUniform_preimage_nearestDiff {d : ℕ} {W : ℝ} (hW : 0 < W) (x : L2 d)
    {S : Set (L2 d)} (hSm : MeasurableSet S)
    (hSbox : ∀ z ∈ S, ∀ i : Fin d, z i ∈ Set.Ico (-(W / 2)) (W / 2)) :
    torusUniform d W {u | nearestDiff W x u ∈ S} =
      (ENNReal.ofReal W)⁻¹ ^ d * volume S := by
  have := isProbabilityMeasure_torusUniform1 hW
  have := isProbabilityMeasure_torusUniformSym1 hW
  have hmp_pi : MeasurePreserving (fun u : Fin d → ℝ => fun i => nearestDiff1 W (x i) (u i))
      (torusUniform d W) (torusUniformSym d W) :=
    measurePreserving_pi _ _ (fun i => measurePreserving_nearestDiff1 hW (x i))
  set S_pi : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' S
  have hS_pi_m : MeasurableSet S_pi :=
    hSm.preimage (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hpre : {u : Fin d → ℝ | nearestDiff W x u ∈ S} =
      (fun u i => nearestDiff1 W (x i) (u i)) ⁻¹' S_pi := rfl
  rw [hpre, hmp_pi.measure_preimage hS_pi_m.nullMeasurableSet,
    torusUniformSym_eq_smul_restrict d hW,
    smul_apply, smul_eq_mul, Measure.restrict_apply hS_pi_m]
  have hsub : S_pi ⊆ Set.univ.pi (fun _ : Fin d => Set.Ico (-(W / 2)) (W / 2)) := by
    intro v hv i _
    exact hSbox (WithLp.toLp 2 v) hv i
  rw [Set.inter_eq_left.2 hsub]
  congr 1
  exact (PiLp.volume_preserving_toLp (ι := Fin d)).measure_preimage hSm.nullMeasurableSet


/-! ### Las Vegas periodic ball-carving algorithm (Theorem 3.1) -/

/-- Number of periodic Euclidean balls sampled in Theorem 3.1:
$U = \lceil (2\sqrt{d})^d \cdot (c + 1) \ln n \rceil$. -/
noncomputable def expSepNumBalls (d n : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil ((2 * Real.sqrt d) ^ d * ((c + 1) * Real.log n))

/-- Monotonicity helper bounding `expSepNumBalls d n c` by any ceiling `Nat.ceil B`. -/
theorem expSepNumBalls_le_ceil {d n : ℕ} {c B : ℝ}
    (h : (2 * Real.sqrt d) ^ d * ((c + 1) * Real.log n) ≤ B) :
    expSepNumBalls d n c ≤ Nat.ceil B := by
  unfold expSepNumBalls
  exact Nat.ceil_mono h

/-- Predicate that point $x \in \ell_2^d$ is covered by the periodic ball grid centered at $u$ with
period $W$ and radius $R$. -/
def isBallCovered {d : ℕ} (W R : ℝ) (x : L2 d) (u : Fin d → ℝ) : Prop :=
  ‖nearestDiff W x u‖ ≤ R

theorem measurableSet_isBallCovered {d : ℕ} (W R : ℝ) (x : L2 d) :
    MeasurableSet {u : Fin d → ℝ | isBallCovered W R x u} := by
  unfold isBallCovered
  exact measurableSet_Iic.preimage (continuous_norm.measurable.comp (measurable_nearestDiff W x))

/-- First ball index $j \in \mathrm{Fin}\ U$ covering $x$, if any. -/
noncomputable def firstCoveringBall {d U : ℕ} (W R : ℝ) (x : L2 d)
    (ω : Fin U → Fin d → ℝ) : Option (Fin U) := by
  classical
  let S : Finset (Fin U) := Finset.univ.filter (fun j => isBallCovered W R x (ω j))
  exact if hS : S.Nonempty then some (S.min' hS) else none

/-- Cluster label `(j, k)` assigned to $x$ by periodic ball carving, or `none` if uncovered. -/
noncomputable def ballCarvingLabel {d U : ℕ} (W R : ℝ) (x : L2 d)
    (ω : Fin U → Fin d → ℝ) : Option (Fin U × (Fin d → ℤ)) :=
  (firstCoveringBall W R x ω).map (fun j => (j, nearestShift W x (ω j)))

/-- Las Vegas periodic ball-carving algorithm for Theorem 3.1 (`thm:exp-sep-decom`,
`main.tex:1051-1059`). Returns `some P` when every $x \in X$ is covered by at least one of the $U$
periodic ball grids, and `none` ("Fail") otherwise, paired with its real-RAM step count. -/
noncomputable def expSepDecomAlg {d : ℕ} (X : Finset (L2 d)) (Δ c : ℝ)
    (ω : Fin (expSepNumBalls d X.card c) → Fin d → ℝ) :
    Timed (Option (MetricPartition ↥(X : Set (L2 d)))) := by
  classical
  let U := expSepNumBalls d X.card c
  let W := 2 * Δ
  let R := Δ / 2
  let steps : ℕ := (2 * d + 2) * X.card * U + 1
  exact if ∀ x ∈ X, (firstCoveringBall W R x ω).isSome then
    ⟨some (MetricPartition.ofFun (fun x : ↥(X : Set (L2 d)) => ballCarvingLabel W R x.1 ω)),
      steps⟩
  else
    ⟨none, steps⟩

private theorem firstCoveringBall_eq_some_iff {d U : ℕ} {W R : ℝ} {x : L2 d}
    {ω : Fin U → Fin d → ℝ} {j : Fin U} :
    firstCoveringBall W R x ω = some j ↔
      isBallCovered W R x (ω j) ∧ ∀ i : Fin U, i < j → ¬ isBallCovered W R x (ω i) := by
  classical
  unfold firstCoveringBall
  dsimp only
  split_ifs with hS
  · simp only [Option.some.injEq]
    set S := Finset.univ.filter (fun k : Fin U => isBallCovered W R x (ω k))
    constructor
    · rintro rfl
      refine ⟨(Finset.mem_filter.1 (Finset.min'_mem S hS)).2, fun i hilt hcov => ?_⟩
      have hle := Finset.min'_le S i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hcov⟩)
      exact not_lt_of_ge hle hilt
    · rintro ⟨hcov, hfirst⟩
      apply le_antisymm
      · exact Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcov⟩)
      · by_contra hlt
        push Not at hlt
        exact hfirst _ hlt (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  · simp only [false_iff]
    rintro ⟨hcov, _⟩
    exact hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hcov⟩⟩

private theorem firstCoveringBall_isSome_iff {d U : ℕ} {W R : ℝ} {x : L2 d}
    {ω : Fin U → Fin d → ℝ} :
    (firstCoveringBall W R x ω).isSome ↔ ∃ j : Fin U, isBallCovered W R x (ω j) := by
  classical
  unfold firstCoveringBall
  dsimp only
  split_ifs with hS
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨j, hj⟩ := hS
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj⟩
    exact hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩

/-- If $x, y$ are both covered by the same periodic shift $u$ with the same lattice point $k$, then
$\|x - y\|_2 \le 2R$. -/
private theorem dist_le_two_mul_of_same_shift {d : ℕ} {W R : ℝ} {x y : L2 d} {u : Fin d → ℝ}
    (hx : isBallCovered W R x u) (hy : isBallCovered W R y u)
    (hk : nearestShift W x u = nearestShift W y u) :
    dist x y ≤ 2 * R := by
  have hdiff : x - y = nearestDiff W x u - nearestDiff W y u := by
    ext i
    have hki : nearestShift1 W (x i) (u i) = nearestShift1 W (y i) (u i) := congrFun hk i
    simp only [PiLp.sub_apply, nearestDiff, nearestDiff1, hki]
    ring
  rw [dist_eq_norm, hdiff]
  calc ‖nearestDiff W x u - nearestDiff W y u‖
      ≤ ‖nearestDiff W x u‖ + ‖nearestDiff W y u‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add hx hy
    _ = 2 * R := by ring

/-- When $\|x - y\|_2 < \Delta$ ($W = 2\Delta$, $R = \Delta/2$), being covered by the same periodic
grid $u$ forces $x$ and $y$ to share the same lattice translate $k(x, u) = k(y, u)$. -/
private theorem nearestShift_eq_of_covered_of_dist_lt {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : L2 d} (hxy : dist x y < Δ) {u : Fin d → ℝ}
    (hx : isBallCovered (2 * Δ) (Δ / 2) x u) (hy : isBallCovered (2 * Δ) (Δ / 2) y u) :
    nearestShift (2 * Δ) x u = nearestShift (2 * Δ) y u := by
  ext i
  by_contra hne
  have hdiff_int : (1 : ℝ) ≤ |(nearestShift1 (2 * Δ) (x i) (u i) : ℝ) -
      (nearestShift1 (2 * Δ) (y i) (u i) : ℝ)| := by
    have hne_z : nearestShift1 (2 * Δ) (x i) (u i) - nearestShift1 (2 * Δ) (y i) (u i) ≠ 0 :=
      sub_ne_zero.2 hne
    have h1 : (1 : ℤ) ≤ |nearestShift1 (2 * Δ) (x i) (u i) -
        nearestShift1 (2 * Δ) (y i) (u i)| := Int.one_le_abs hne_z
    exact_mod_cast h1
  have hcoord_x : |nearestDiff1 (2 * Δ) (x i) (u i)| ≤ Δ / 2 := by
    have h1 := PiLp.norm_apply_le (nearestDiff (2 * Δ) x u) i
    simpa [nearestDiff, Real.norm_eq_abs] using h1.trans hx
  have hcoord_y : |nearestDiff1 (2 * Δ) (y i) (u i)| ≤ Δ / 2 := by
    have h1 := PiLp.norm_apply_le (nearestDiff (2 * Δ) y u) i
    simpa [nearestDiff, Real.norm_eq_abs] using h1.trans hy
  have hcoord_xy : |x i - y i| ≤ dist x y := by
    have h1 := PiLp.norm_apply_le (x - y) i
    simpa [dist_eq_norm, Real.norm_eq_abs] using h1
  have hid : (2 * Δ) * ((nearestShift1 (2 * Δ) (x i) (u i) : ℝ) -
      (nearestShift1 (2 * Δ) (y i) (u i) : ℝ)) =
      (x i - y i) - nearestDiff1 (2 * Δ) (x i) (u i) + nearestDiff1 (2 * Δ) (y i) (u i) := by
    simp only [nearestDiff1]; ring
  have hge : 2 * Δ ≤ |x i - y i - nearestDiff1 (2 * Δ) (x i) (u i) +
      nearestDiff1 (2 * Δ) (y i) (u i)| := by
    rw [← hid, abs_mul, abs_of_pos (by linarith : 0 < 2 * Δ)]
    nlinarith
  have hle : |x i - y i - nearestDiff1 (2 * Δ) (x i) (u i) +
      nearestDiff1 (2 * Δ) (y i) (u i)| ≤
      |x i - y i| + |nearestDiff1 (2 * Δ) (x i) (u i)| +
      |nearestDiff1 (2 * Δ) (y i) (u i)| := by
    have h1 := abs_add_le (x i - y i - nearestDiff1 (2 * Δ) (x i) (u i))
      (nearestDiff1 (2 * Δ) (y i) (u i))
    have h2 := abs_sub (x i - y i) (nearestDiff1 (2 * Δ) (x i) (u i))
    linarith
  linarith

/-- For $\|x - y\|_2 < \Delta$, the event that $u$ covers $x$ but not $y$ equals
`nearestDiff (2 * Δ) x u ∈ closedBall 0 (Δ / 2) \ closedBall (x - y) (Δ / 2)`. -/
private theorem isBallCovered_sdiff_eq {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : L2 d} (hxy : dist x y < Δ) :
    {u : Fin d → ℝ | isBallCovered (2 * Δ) (Δ / 2) x u ∧ ¬ isBallCovered (2 * Δ) (Δ / 2) y u} =
      {u : Fin d → ℝ | nearestDiff (2 * Δ) x u ∈
        Metric.closedBall (0 : L2 d) (Δ / 2) \ Metric.closedBall (x - y) (Δ / 2)} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
    isBallCovered]
  constructor
  · rintro ⟨hx, hny⟩
    refine ⟨hx, fun hy' => hny ?_⟩
    -- Show `nearestShift (2*Δ) y u = nearestShift (2*Δ) x u`, hence `nearestDiff y u = nearestDiff
    -- x u - (x - y)`.
    have hshift_eq : nearestShift (2 * Δ) y u = nearestShift (2 * Δ) x u := by
      ext i
      dsimp only [nearestShift]
      apply nearestShift1_eq_of_mem_Ico (by linarith : 0 < 2 * Δ)
      · have hcoord : |nearestDiff1 (2 * Δ) (x i) (u i) - (x i - y i)| ≤ Δ / 2 := by
          have h1 := PiLp.norm_apply_le (nearestDiff (2 * Δ) x u - (x - y)) i
          simpa [dist_eq_norm, Real.norm_eq_abs, nearestDiff] using h1.trans hy'
        have hid : y i - u i - 2 * Δ * (nearestShift1 (2 * Δ) (x i) (u i) : ℝ) =
            nearestDiff1 (2 * Δ) (x i) (u i) - (x i - y i) := by
          simp only [nearestDiff1]; ring
        rw [hid]
        linarith [(abs_le.1 hcoord).1]
      · have hcoord : |nearestDiff1 (2 * Δ) (x i) (u i) - (x i - y i)| ≤ Δ / 2 := by
          have h1 := PiLp.norm_apply_le (nearestDiff (2 * Δ) x u - (x - y)) i
          simpa [dist_eq_norm, Real.norm_eq_abs, nearestDiff] using h1.trans hy'
        have hid : y i - u i - 2 * Δ * (nearestShift1 (2 * Δ) (x i) (u i) : ℝ) =
            nearestDiff1 (2 * Δ) (x i) (u i) - (x i - y i) := by
          simp only [nearestDiff1]; ring
        rw [hid]
        linarith [(abs_le.1 hcoord).2]
    have hdiff_eq : nearestDiff (2 * Δ) y u = nearestDiff (2 * Δ) x u - (x - y) := by
      ext i
      have hki : nearestShift1 (2 * Δ) (y i) (u i) = nearestShift1 (2 * Δ) (x i) (u i) :=
        congrFun hshift_eq i
      simp only [nearestDiff, nearestDiff1, PiLp.sub_apply, hki]
      ring
    rw [hdiff_eq]
    simpa [dist_eq_norm] using hy'
  · rintro ⟨hx, hny'⟩
    refine ⟨hx, fun hy => hny' ?_⟩
    have hk := nearestShift_eq_of_covered_of_dist_lt hΔ hxy hx hy
    have hdiff_eq : nearestDiff (2 * Δ) x u - (x - y) = nearestDiff (2 * Δ) y u := by
      ext i
      have hki : nearestShift1 (2 * Δ) (x i) (u i) = nearestShift1 (2 * Δ) (y i) (u i) :=
        congrFun hk i
      simp only [nearestDiff, nearestDiff1, PiLp.sub_apply, hki]
      ring
    rw [dist_eq_norm, hdiff_eq]
    exact hy

/-- Theorem 3.1 (`thm:exp-sep-decom`, `main.tex:1051-1059`, Andoni–Indyk FOCS 2006 Section 3):
for any $n$-point dataset $X \subseteq \ell_2^d$ ($d \ge 1$, $n \ge 2$), diameter bound
$\Delta > 0$, and confidence exponent $c \ge 1$, `expSepDecomAlg` is a Las Vegas
$(11\sqrt{d}, \Delta)$-separating decomposition succeeding with probability at least $1 - n^{-c}$
and running in worst-case real-RAM time
$O(n d \cdot (2\sqrt{d})^d \cdot c \log n) = \tilde{O}(n \cdot 2^{d \log d})$. -/
theorem thm_exp_sep_decom {d : ℕ} (hd : 1 ≤ d) (X : Finset (L2 d)) (hn : 2 ≤ X.card)
    {Δ c : ℝ} (hΔ : 0 < Δ) (hc : 1 ≤ c) :
    let U := expSepNumBalls d X.card c
    let μ := torusPiMeasure d U (2 * Δ)
    IsLasVegasSepDecomp μ (fun ω => (expSepDecomAlg X Δ c ω).val)
      ((X.card : ℝ) ^ (-c)) (11 * Real.sqrt d) Δ ∧
    (∀ ω, ((expSepDecomAlg X Δ c ω).steps : ℝ) ≤
      (2 * (d : ℝ) + 2) * (X.card : ℝ) *
        ((2 * Real.sqrt d) ^ d * ((c + 1) * Real.log X.card) + 1) + 1) := by
  classical
  set U := expSepNumBalls d X.card c
  set W := 2 * Δ
  set R := Δ / 2
  have hW : 0 < W := by positivity
  have hR : 0 < R := by positivity
  have := isProbabilityMeasure_torusUniform1 hW
  have := isProbabilityMeasure_torusUniform d hW
  have := isProbabilityMeasure_torusPiMeasure d U hW
  set μ1 := torusUniform d W
  set μ := torusPiMeasure d U W
  -- Single-ball covering probability `p0 = vol(B(0, R)) / W^d`.
  have hbox_ball : ∀ z ∈ Metric.closedBall (0 : L2 d) R,
      ∀ i : Fin d, z i ∈ Set.Ico (-(W / 2)) (W / 2) := by
    intro z hz i
    have hi : |z i| ≤ R := by
      have h1 := PiLp.norm_apply_le z i
      simpa [Real.norm_eq_abs] using h1.trans (by simpa [Metric.mem_closedBall,
        dist_zero_right] using hz)
    have hWR : R = Δ / 2 ∧ W = 2 * Δ := ⟨rfl, rfl⟩
    exact ⟨by linarith [(abs_le.1 hi).1, hWR.1, hWR.2], by linarith [(abs_le.1 hi).2, hWR.1, hWR.2]⟩
  have hcov_prob : ∀ x : L2 d,
      μ1 {u | isBallCovered W R x u} =
        (ENNReal.ofReal W)⁻¹ ^ d * volume (Metric.closedBall (0 : L2 d) R) := by
    intro x
    have hset : {u : Fin d → ℝ | isBallCovered W R x u} =
        {u | nearestDiff W x u ∈ Metric.closedBall (0 : L2 d) R} := by
      ext u; simp [isBallCovered, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact torusUniform_preimage_nearestDiff hW x measurableSet_closedBall hbox_ball
  set p0 : ℝ := ((ENNReal.ofReal W)⁻¹ ^ d * volume (Metric.closedBall (0 : L2 d) R)).toReal
  have hp0_eq : ∀ x : L2 d, μ1.real {u | isBallCovered W R x u} = p0 := by
    intro x; simp [Measure.real, hcov_prob x, p0]
  have hp0_ge : (1 : ℝ) / (2 * Real.sqrt d) ^ d ≤ p0 := by
    have hne_top : (ENNReal.ofReal W)⁻¹ ^ d * volume (Metric.closedBall (0 : L2 d) R) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hW).ne'))
        (volume_closedBall_ne_top R)
    have hlb : (ENNReal.ofReal W)⁻¹ ^ d * ENNReal.ofReal ((2 * R / Real.sqrt d) ^ d) ≤
        (ENNReal.ofReal W)⁻¹ ^ d * volume (Metric.closedBall (0 : L2 d) R) := by
      gcongr
      exact volume_closedBall_lower_bound hd hR
    have hlb_r := ENNReal.toReal_mono hne_top hlb
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hW.le, ENNReal.toReal_ofReal (by positivity)] at hlb_r
    have hsimp : W⁻¹ ^ d * (2 * R / Real.sqrt d) ^ d = 1 / (2 * Real.sqrt d) ^ d := by
      rw [← mul_pow, one_div, ← inv_pow]
      congr 1
      have hsd : Real.sqrt d ≠ 0 := by positivity
      simp only [W, R]
      field_simp [hΔ.ne', hsd]
    linarith
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (by positivity) hp0_ge
  have hp0_le1 : p0 ≤ 1 := by
    rw [← hp0_eq 0]; simp
  -- Success event `V` and measurability.
  set V : Set (Fin U → Fin d → ℝ) := {ω | (expSepDecomAlg X Δ c ω).val.isSome}
  have hV_eq : V = ⋂ x ∈ (X : Set (L2 d)), ⋃ j : Fin U,
      {ω | isBallCovered W R x (ω j)} := by
    ext ω
    simp only [V, expSepDecomAlg, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Finset.mem_coe]
    split_ifs with hall
    · simp only [Option.isSome_some, true_iff]
      intro x hx
      exact firstCoveringBall_isSome_iff.1 (hall x hx)
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hcov
      exact hall (fun x hx => firstCoveringBall_isSome_iff.2 (hcov x hx))
  have hV_meas : MeasurableSet V := by
    rw [hV_eq]
    refine MeasurableSet.biInter X.countable_toSet (fun x _ => ?_)
    exact MeasurableSet.iUnion (fun j =>
      (measurableSet_isBallCovered W R x).preimage (measurable_pi_apply j))
  -- Failure probability `≤ n^{-c}`.
  have hfail_pt : ∀ x : L2 d,
      μ.real {ω | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)} = (1 - p0) ^ U := by
    intro x
    have hset : {ω : Fin U → Fin d → ℝ | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)} =
        Set.univ.pi (fun _ : Fin U => {u | isBallCovered W R x u}ᶜ) := by
      ext ω; simp
    rw [hset, Measure.real, show μ = Measure.pi (fun _ : Fin U => μ1) from rfl,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1
    rw [← Measure.real, probReal_compl_eq_one_sub (measurableSet_isBallCovered W R x), hp0_eq x]
  have hfail_le : μ.real Vᶜ ≤ (X.card : ℝ) ^ (-c) := by
    have hVc_sub : Vᶜ ⊆ ⋃ x ∈ (X : Set (L2 d)),
        {ω : Fin U → Fin d → ℝ | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)} := by
      intro ω hω
      rw [hV_eq, Set.mem_compl_iff] at hω
      simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
      obtain ⟨x, hx, hnone⟩ := hω
      exact Set.mem_biUnion hx hnone
    have hsum : μ.real Vᶜ ≤ ∑ x ∈ X, μ.real {ω | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)} := by
      calc μ.real Vᶜ
          ≤ μ.real (⋃ x ∈ (X : Set (L2 d)),
              {ω | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)}) :=
            measureReal_mono hVc_sub (measure_ne_top _ _)
        _ ≤ ∑ x ∈ X, μ.real {ω | ∀ j : Fin U, ¬ isBallCovered W R x (ω j)} :=
            measureReal_biUnion_finset_le X _
    have hsingle : (1 - p0) ^ U ≤ (X.card : ℝ) ^ (-(c + 1)) := by
      have h1 : 1 - p0 ≤ Real.exp (-p0) := by linarith [Real.add_one_le_exp (-p0)]
      have h2 : (1 - p0) ^ U ≤ Real.exp (-(p0 * (U : ℝ))) := by
        calc (1 - p0) ^ U ≤ (Real.exp (-p0)) ^ U := pow_le_pow_left₀ (by linarith) h1 U
          _ = Real.exp ((U : ℝ) * (-p0)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(p0 * (U : ℝ))) := by ring_nf
      have hn_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
      have hlog_pos : 0 < Real.log X.card :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X.card))
      have hU_ge : (2 * Real.sqrt d) ^ d * ((c + 1) * Real.log X.card) ≤ (U : ℝ) := Nat.le_ceil _
      have hpU : (c + 1) * Real.log X.card ≤ p0 * (U : ℝ) := by
        calc (c + 1) * Real.log X.card
            = (1 / (2 * Real.sqrt d) ^ d) *
                ((2 * Real.sqrt d) ^ d * ((c + 1) * Real.log X.card)) := by
              have hne : (2 * Real.sqrt d) ^ d ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ p0 * (U : ℝ) := mul_le_mul hp0_ge hU_ge (by positivity) hp0_pos.le
      have hexp_le : Real.exp (-(p0 * (U : ℝ))) ≤ (X.card : ℝ) ^ (-(c + 1)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.2
        linarith
      exact h2.trans hexp_le
    calc μ.real Vᶜ
        ≤ ∑ x ∈ X, (1 - p0) ^ U := by simpa only [hfail_pt] using hsum
      _ = (X.card : ℝ) * (1 - p0) ^ U := by simp
      _ ≤ (X.card : ℝ) * (X.card : ℝ) ^ (-(c + 1)) :=
          mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
      _ = (X.card : ℝ) ^ (-c) := by
          have hn_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
          rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
          congr 1; ring
  have hV_prob : 1 - (X.card : ℝ) ^ (-c) ≤ μ.real V := by
    have hcomp := probReal_compl_eq_one_sub (μ := μ) hV_meas
    linarith
  have hV_half : (1 / 2 : ℝ) ≤ μ.real V := by
    have hn2 : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hn
    have hpow : (X.card : ℝ) ^ (-c) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), one_div]
      apply inv_anti₀ (by norm_num)
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
        _ ≤ (X.card : ℝ) ^ c := Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
    linarith
  -- Measurability of joint success-and-separation events.
  have hsep_meas : ∀ x y : ↥(X : Set (L2 d)),
      MeasurableSet {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
        P.cluster x ≠ P.cluster y} := by
    intro x y
    have hsame_eq : {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
          P.cluster x = P.cluster y} =
        V ∩ ⋃ j : Fin U,
          ({ω | firstCoveringBall W R x.1 ω = some j} ∩
           {ω | firstCoveringBall W R y.1 ω = some j} ∩
           ⋂ i : Fin d, {ω | nearestShift1 W (x.1 i) (ω j i) =
             nearestShift1 W (y.1 i) (ω j i)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, V]
      constructor
      · rintro ⟨P, hP, hcl⟩
        have hVω : (expSepDecomAlg X Δ c ω).val.isSome := by rw [hP]; rfl
        refine ⟨hVω, ?_⟩
        unfold expSepDecomAlg at hP
        dsimp only at hP
        split_ifs at hP with hall
        · simp only [Option.some.injEq] at hP
          subst hP
          rw [MetricPartition.cluster_eq_iff, MetricPartition.sameCluster_ofFun] at hcl
          obtain ⟨jx, hjx⟩ := Option.isSome_iff_exists.1 (hall x.1 x.2)
          obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.1 (hall y.1 y.2)
          simp only [ballCarvingLabel, hjx, hjy, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hcl
          rcases hcl with ⟨rfl, hk⟩
          exact ⟨jx, ⟨hjx, hjy⟩, fun i => congrFun hk i⟩
      · rintro ⟨hVω, j, ⟨hjx, hjy⟩, hk⟩
        unfold expSepDecomAlg at hVω ⊢
        dsimp only at hVω ⊢
        split_ifs at hVω ⊢ with hall
        · refine ⟨_, rfl, ?_⟩
          rw [MetricPartition.cluster_eq_iff, MetricPartition.sameCluster_ofFun]
          change (firstCoveringBall W R x.1 ω).map
              (fun j => (j, nearestShift W x.1 (ω j))) =
            (firstCoveringBall W R y.1 ω).map
              (fun j => (j, nearestShift W y.1 (ω j)))
          rw [hjx, hjy]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact ⟨trivial, funext hk⟩
        · change (if ∀ x ∈ X, (firstCoveringBall (2 * Δ) (Δ / 2) x ω).isSome = true then
              ({ val := some (MetricPartition.ofFun (fun x : ↥(X : Set (L2 d)) =>
                  ballCarvingLabel (2 * Δ) (Δ / 2) x.1 ω)),
                 steps := (2 * d + 2) * X.card * expSepNumBalls d X.card c + 1 } : Timed _)
            else { val := none,
                   steps := (2 * d + 2) * X.card * expSepNumBalls d X.card c + 1 }).val.isSome =
              true at hVω
          simp only [hall, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hVω
    have hfirst_m : ∀ (z : L2 d) (j : Fin U),
        MeasurableSet {ω | firstCoveringBall W R z ω = some j} := by
      intro z j
      have heq : {ω | firstCoveringBall W R z ω = some j} =
          {ω | isBallCovered W R z (ω j)} ∩
          ⋂ i : Fin U, ⋂ (_ : i < j), {ω | isBallCovered W R z (ω i)}ᶜ := by
        ext ω; simp [firstCoveringBall_eq_some_iff]
      rw [heq]
      refine ((measurableSet_isBallCovered W R z).preimage (measurable_pi_apply j)).inter ?_
      refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => ?_))
      exact ((measurableSet_isBallCovered W R z).preimage (measurable_pi_apply i)).compl
    have hsame_m : MeasurableSet {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
        P.cluster x = P.cluster y} := by
      rw [hsame_eq]
      refine hV_meas.inter (MeasurableSet.iUnion (fun j => ?_))
      refine ((hfirst_m x.1 j).inter (hfirst_m y.1 j)).inter
        (MeasurableSet.iInter (fun i => ?_))
      have hm1 : Measurable (fun ω : Fin U → Fin d → ℝ => nearestShift1 W (x.1 i) (ω j i)) :=
        (measurable_nearestShift1 W (x.1 i)).comp
          ((measurable_pi_apply i).comp (measurable_pi_apply j))
      have hm2 : Measurable (fun ω : Fin U → Fin d → ℝ => nearestShift1 W (y.1 i) (ω j i)) :=
        (measurable_nearestShift1 W (y.1 i)).comp
          ((measurable_pi_apply i).comp (measurable_pi_apply j))
      exact measurableSet_eq_fun hm1 hm2
    have hdiff_eq : {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
          P.cluster x ≠ P.cluster y} =
        V \ {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧ P.cluster x = P.cluster y} := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, V]
      change (∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧ P.cluster x ≠ P.cluster y) ↔
        (expSepDecomAlg X Δ c ω).val.isSome = true ∧
          ¬∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧ P.cluster x = P.cluster y
      cases hval : (expSepDecomAlg X Δ c ω).val with
      | none => simp
      | some P => simp
    rw [hdiff_eq]
    exact hV_meas.diff hsame_m
  -- Assemble `IsLasVegasSepDecomp` and the deterministic step-count bound.
  refine ⟨⟨hΔ, hV_meas, hV_prob, ?_, hsep_meas, ?_⟩, ?_⟩
  · -- Deterministic Δ-boundedness on every successful output.
    intro ω P hP
    rw [MetricPartition.isBounded_iff]
    intro x y hsame
    unfold expSepDecomAlg at hP
    dsimp only at hP
    split_ifs at hP with hall
    · simp only [Option.some.injEq] at hP
      subst hP
      rw [MetricPartition.sameCluster_ofFun] at hsame
      obtain ⟨jx, hjx⟩ := Option.isSome_iff_exists.1 (hall x.1 x.2)
      obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.1 (hall y.1 y.2)
      simp only [ballCarvingLabel, hjx, hjy, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hsame
      rcases hsame with ⟨rfl, hk⟩
      have hcx := (firstCoveringBall_eq_some_iff.1 hjx).1
      have hcy := (firstCoveringBall_eq_some_iff.1 hjy).1
      have hle := dist_le_two_mul_of_same_shift hcx hcy hk
      change dist x.1 y.1 ≤ Δ
      have h2R : 2 * R = Δ := by simp only [R]; ring
      linarith
  · -- Conditioned separation probability `≤ 11 * √d * (dist x y / Δ)`.
    intro x y
    by_cases hfar : Δ ≤ dist x y
    · have h1 : (μ[|V]).real {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
          P.cluster x ≠ P.cluster y} ≤ 1 := by
        have hVpos : μ V ≠ 0 := by
          intro h0
          have : μ.real V = 0 := by simp [Measure.real, h0]
          linarith
        have := cond_isProbabilityMeasure (μ := μ) hVpos
        simp
      have h2 : (1 : ℝ) ≤ 11 * Real.sqrt d * (dist x y / Δ) := by
        have hsd : (1 : ℝ) ≤ Real.sqrt d := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast hd
        have hr : (1 : ℝ) ≤ dist x y / Δ := (one_le_div hΔ).2 hfar
        nlinarith
      exact h1.trans h2
    · push Not at hfar
      set Ex : Set (Fin d → ℝ) := {u | isBallCovered W R x.1 u}
      set Ey : Set (Fin d → ℝ) := {u | isBallCovered W R y.1 u}
      set Ehit : Set (Fin d → ℝ) := Ex ∪ Ey
      set Esym : Set (Fin d → ℝ) := (Ex \ Ey) ∪ (Ey \ Ex)
      have hEx_m : MeasurableSet Ex := measurableSet_isBallCovered W R x.1
      have hEy_m : MeasurableSet Ey := measurableSet_isBallCovered W R y.1
      have hEhit_m : MeasurableSet Ehit := hEx_m.union hEy_m
      have hEsym_m : MeasurableSet Esym := (hEx_m.diff hEy_m).union (hEy_m.diff hEx_m)
      -- Separation on `V` implies some `j` is the first hit of `Ehit` and falls in `Esym`.
      have hsep_sub : {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧
            P.cluster x ≠ P.cluster y} ⊆
          ⋃ j : Fin U, {ω | (∀ i : Fin U, i < j → ω i ∉ Ehit) ∧ ω j ∈ Esym} := by
        intro ω ⟨P, hP, hne⟩
        unfold expSepDecomAlg at hP
        dsimp only at hP
        split_ifs at hP with hall
        · simp only [Option.some.injEq] at hP
          subst hP
          obtain ⟨jx, hjx⟩ := Option.isSome_iff_exists.1 (hall x.1 x.2)
          obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.1 (hall y.1 y.2)
          have ⟨hcx, hfx⟩ := firstCoveringBall_eq_some_iff.1 hjx
          have ⟨hcy, hfy⟩ := firstCoveringBall_eq_some_iff.1 hjy
          rw [MetricPartition.cluster_ne_iff, MetricPartition.sameCluster_ofFun] at hne
          simp only [ballCarvingLabel, hjx, hjy, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hne
          have hj_ne : jx ≠ jy := by
            intro hjeq
            subst hjeq
            exact hne ⟨rfl, nearestShift_eq_of_covered_of_dist_lt hΔ hfar hcx hcy⟩
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · refine Set.mem_iUnion.2 ⟨jx, fun i hi => ?_, Or.inl ⟨hcx, hfy jx hlt⟩⟩
            rintro (h1 | h2)
            · exact hfx i hi h1
            · exact hfy i (hi.trans hlt) h2
          · refine Set.mem_iUnion.2 ⟨jy, fun i hi => ?_, Or.inr ⟨hcy, hfx jy hgt⟩⟩
            rintro (h1 | h2)
            · exact hfx i (hi.trans hgt) h1
            · exact hfy i hi h2
      -- Measure of each `j`-th term by independence of coordinates.
      have hj_prob : ∀ j : Fin U,
          μ.real {ω | (∀ i : Fin U, i < j → ω i ∉ Ehit) ∧ ω j ∈ Esym} =
            (1 - μ1.real Ehit) ^ j.1 * μ1.real Esym := by
        intro j
        let S : Fin U → Set (Fin d → ℝ) := fun i =>
          if i < j then Ehitᶜ else if i = j then Esym else Set.univ
        have hset : {ω : Fin U → Fin d → ℝ | (∀ i : Fin U, i < j → ω i ∉ Ehit) ∧ ω j ∈ Esym} =
            Set.univ.pi S := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
          constructor
          · rintro ⟨h1, h2⟩ i
            split_ifs with hlt heq
            · exact h1 i hlt
            · subst heq; exact h2
            · trivial
          · intro h
            refine ⟨fun i hi => ?_, ?_⟩
            · have hi' := h i
              rw [ite_eq_left_iff.2 (fun hn => absurd hi hn)] at hi'
              exact hi'
            · have hj' := h j
              rw [ite_eq_right_iff.2 (fun hlt => absurd hlt (lt_irrefl j)),
                ite_eq_left_iff.2 (fun hn => absurd rfl hn)] at hj'
              exact hj'
        rw [hset, Measure.real, show μ = Measure.pi (fun _ : Fin U => μ1) from rfl,
          Measure.pi_pi, ENNReal.toReal_prod]
        have hprod_eval : ∏ i : Fin U, (μ1 (S i)).toReal =
            (∏ i ∈ Finset.univ.filter (fun i : Fin U => i < j), (1 - μ1.real Ehit)) *
            μ1.real Esym := by
          have h1 : ∏ i : Fin U, (μ1 (S i)).toReal =
              ∏ i : Fin U, (if i < j then 1 - μ1.real Ehit else if i =
                j then μ1.real Esym else 1) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            dsimp only [S]
            split_ifs
            · rw [← Measure.real, probReal_compl_eq_one_sub hEhit_m]
            · rfl
            · simp
          rw [h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hjval : (if j < j then 1 - μ1.real Ehit else if j = j then μ1.real Esym else 1) =
              μ1.real Esym := by simp
          rw [hjval, mul_comm]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun i => i < j)]
          have hfilt_eq : (Finset.univ.erase j).filter (fun i => i < j) =
              Finset.univ.filter (fun i => i < j) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
          have hpart1 : ∏ i ∈ (Finset.univ.erase j).filter (fun i => i < j),
                (if i < j then 1 - μ1.real Ehit else if i = j then μ1.real Esym else 1) =
              ∏ _i ∈ Finset.univ.filter (fun i => i < j), (1 - μ1.real Ehit) := by
            rw [hfilt_eq]
            refine Finset.prod_congr rfl (fun i hi => ?_)
            simp [(Finset.mem_filter.1 hi).2]
          have hpart2 : ∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ i < j),
                (if i < j then 1 - μ1.real Ehit else if i = j then μ1.real Esym else 1) = 1 := by
            refine Finset.prod_eq_one (fun i hi => ?_)
            have ⟨hne, hnlt⟩ := Finset.mem_filter.1 hi
            have hnej : i ≠ j := (Finset.mem_erase.1 hne).1
            simp [hnlt, hnej]
          rw [hpart1, hpart2, mul_one]
        rw [hprod_eval, Finset.prod_const]
        have hcard : (Finset.univ.filter (fun i : Fin U => i < j)).card = j.1 := by
          let e : {i : Fin U // i < j} ≃ Fin j.1 :=
            { toFun := fun ⟨i, hi⟩ => ⟨i.1, hi⟩
              invFun := fun k => ⟨⟨k.1, k.2.trans j.2⟩, k.2⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
        rw [hcard]
      -- Geometric series sum `≤ μ1.real Esym / p0`.
      have hEhit_ge : p0 ≤ μ1.real Ehit := by
        rw [← hp0_eq x.1]
        exact measureReal_mono Set.subset_union_left
      have hEhit_pos : 0 < μ1.real Ehit := lt_of_lt_of_le hp0_pos hEhit_ge
      have hEhit_le1 : μ1.real Ehit ≤ 1 := by simp
      have hsum_geom : ∑ j : Fin U, (1 - μ1.real Ehit) ^ j.1 ≤ 1 / p0 := by
        set q := 1 - μ1.real Ehit
        have hq0 : 0 ≤ q := by linarith
        have hq1 : q < 1 := by linarith
        have hgeom : ∑ j : Fin U, q ^ j.1 = ∑ k ∈ Finset.range U, q ^ k := by
          rw [Fin.sum_univ_eq_sum_range]
        rw [hgeom, geom_sum_eq hq1.ne]
        have h1mq : 1 - q = μ1.real Ehit := by ring
        have hnum : 1 - q ^ U ≤ 1 := by linarith [pow_nonneg hq0 U]
        calc (q ^ U - 1) / (q - 1) = (1 - q ^ U) / (1 - q) := by
              have hne : q - 1 ≠ 0 := by linarith
              field_simp [hne]; ring
          _ ≤ 1 / μ1.real Ehit := by rw [h1mq]; exact div_le_div_of_nonneg_right hnum hEhit_pos.le
          _ ≤ 1 / p0 := one_div_le_one_div_of_le hp0_pos hEhit_ge
      -- Bound `μ1.real Esym / p0 ≤ (8 * √d / 3) * (dist x y / R)`.
      have hdiff_vol : ∀ (a b : L2 d), dist a b < Δ →
          μ1.real ({u | isBallCovered W R a u} \ {u | isBallCovered W R b u}) ≤
            (4 * Real.sqrt d / 3) * (dist a b / R) * p0 := by
        intro a b hab
        have hset := isBallCovered_sdiff_eq hΔ hab
        have hbox_diff : ∀ z ∈ Metric.closedBall (0 : L2 d) R \ Metric.closedBall (a - b) R,
            ∀ i : Fin d, z i ∈ Set.Ico (-(W / 2)) (W / 2) :=
          fun z hz i => hbox_ball z hz.1 i
        have hm := torusUniform_preimage_nearestDiff hW a
          (measurableSet_closedBall.diff measurableSet_closedBall) hbox_diff
        have hset_eq : {u | isBallCovered W R a u} \ {u | isBallCovered W R b u} =
            {u | nearestDiff W a u ∈
              Metric.closedBall (0 : L2 d) R \ Metric.closedBall (a - b) R} := hset
        rw [Measure.real, hset_eq, hm, ENNReal.toReal_mul]
        have hp0_expand : p0 = ((ENNReal.ofReal W)⁻¹ ^ d).toReal *
            (volume (Metric.closedBall (0 : L2 d) R)).toReal := by
          simp only [p0, ENNReal.toReal_mul]
        rw [hp0_expand]
        have hbd := volume_closedBall_diff_le hd hR (a - b)
        rw [← dist_eq_norm] at hbd
        have hinv_nn : 0 ≤ ((ENNReal.ofReal W)⁻¹ ^ d).toReal := ENNReal.toReal_nonneg
        calc ((ENNReal.ofReal W)⁻¹ ^ d).toReal *
              (volume (Metric.closedBall (0 : L2 d) R \ Metric.closedBall (a - b) R)).toReal
            ≤ ((ENNReal.ofReal W)⁻¹ ^ d).toReal *
              ((4 * Real.sqrt d / 3) * (dist a b / R) *
                (volume (Metric.closedBall (0 : L2 d) R)).toReal) :=
              mul_le_mul_of_nonneg_left hbd hinv_nn
          _ = (4 * Real.sqrt d / 3) * (dist a b / R) *
              (((ENNReal.ofReal W)⁻¹ ^ d).toReal *
                (volume (Metric.closedBall (0 : L2 d) R)).toReal) := by ring
      have hEsym_le : μ1.real Esym ≤ (8 * Real.sqrt d / 3) * (dist x y / R) * p0 := by
        have h1 := measureReal_union_le (μ := μ1) (Ex \ Ey) (Ey \ Ex)
        have h2 := hdiff_vol x.1 y.1 hfar
        have h3 := hdiff_vol y.1 x.1 (by rwa [dist_comm])
        rw [dist_comm] at h3
        have hdist_eq : dist x.1 y.1 = dist x y := rfl
        rw [hdist_eq] at h2 h3
        linarith
      -- Combine conditional probability `μ[|V].real S = μ.real (V ∩ S) / μ.real V ≤ 2 * μ.real S`.
      set Esep : Set (Fin U → Fin d → ℝ) :=
        {ω | ∃ P, (expSepDecomAlg X Δ c ω).val = some P ∧ P.cluster x ≠ P.cluster y}
      have hEsep_sub_V : Esep ⊆ V := by
        intro ω ⟨P, hP, _⟩; simp [V, hP]
      have hcond_eq : (μ[|V]).real Esep = μ.real Esep / μ.real V := by
        rw [Measure.real, cond_apply hV_meas, Set.inter_eq_right.2 hEsep_sub_V,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
          inv_mul_eq_div]
      have hEsep_le : μ.real Esep ≤ (8 * Real.sqrt d / 3) * (dist x y / R) := by
        calc μ.real Esep
            ≤ μ.real (⋃ j : Fin U,
                {ω | (∀ i : Fin U, i < j → ω i ∉ Ehit) ∧ ω j ∈ Esym}) :=
              measureReal_mono hsep_sub
          _ ≤ ∑ j : Fin U, μ.real {ω | (∀ i : Fin U, i < j → ω i ∉ Ehit) ∧ ω j ∈ Esym} :=
              measureReal_iUnion_fintype_le _
          _ = (∑ j : Fin U, (1 - μ1.real Ehit) ^ j.1) * μ1.real Esym := by
              simp_rw [hj_prob, Finset.sum_mul]
          _ ≤ (1 / p0) * ((8 * Real.sqrt d / 3) * (dist x y / R) * p0) :=
              mul_le_mul hsum_geom hEsym_le measureReal_nonneg (by positivity)
          _ = (8 * Real.sqrt d / 3) * (dist x y / R) := by
              field_simp [hp0_pos.ne']
      rw [hcond_eq]
      have hdiv_le : μ.real Esep / μ.real V ≤ 2 * μ.real Esep := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [measureReal_nonneg (μ := μ) (s := Esep)]
      have hR_eq : dist x y / R = 2 * (dist x y / Δ) := by
        simp only [R]; field_simp [hΔ.ne']
      have hnonneg : 0 ≤ Real.sqrt d * (dist x y / Δ) := by positivity
      calc μ.real Esep / μ.real V
          ≤ 2 * ((8 * Real.sqrt d / 3) * (2 * (dist x y / Δ))) := by
            rw [← hR_eq]; linarith
        _ = (32 / 3) * (Real.sqrt d * (dist x y / Δ)) := by ring
        _ ≤ 11 * Real.sqrt d * (dist x y / Δ) := by linarith
  · -- Deterministic step-count upper bound.
    intro ω
    have hsteps_eq : (expSepDecomAlg X Δ c ω).steps = (2 * d + 2) * X.card * U + 1 := by
      unfold expSepDecomAlg
      dsimp only
      split_ifs <;> rfl
    rw [hsteps_eq]
    have hlog_nn : 0 ≤ Real.log X.card :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X.card))
    have hU_le : (U : ℝ) ≤ (2 * Real.sqrt d) ^ d * ((c + 1) * Real.log X.card) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hU_le
      (by positivity : 0 ≤ (2 * (d : ℝ) + 2) * (X.card : ℝ))
    linarith

end Papers.arxiv_2608_22488
