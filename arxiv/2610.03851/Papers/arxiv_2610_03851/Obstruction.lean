module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2610_03851.PointwiseBound

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Parameter Reduction and Convex-Combination Obstruction Measure

This module formalizes the finite parameter-reduction lemma for integrated recovering-pair
potentials and constructs Simone Costa's explicit symmetric rational probability measure supported
strictly inside `marginalDomain muMinus` (`μ_- = 11197 / 5000 = 2.2394`), proving that no finite
convex combination of `qBound` and the potentials `wBound lam tau` (`0 ≤ lam ≤ tau ≤ 1`) can be
bounded above by `Real.logb 2 muMinus` throughout `marginalDomain muMinus`.

## Main declarations

* `Papers.arxiv_2610_03851.paramSupport`,
  `Papers.arxiv_2610_03851.exists_mem_paramSupport_isMinOn_integral_wBound`,
  `Papers.arxiv_2610_03851.forall_integral_wBound_gt_of_paramSupport`: finite candidate parameter
  set `S_ν = {0, 1} ∪ π₁(supp ν) ∪ π₂(supp ν)` and reduction of the minimization of
  `∫ W_{λ, τ} dν` over `0 ≤ λ ≤ τ ≤ 1` to ordered pairs in `S_ν`.
* `Papers.arxiv_2610_03851.certBinEntLower`, `Papers.arxiv_2610_03851.certBinEntLower_le`,
  `Papers.arxiv_2610_03851.wBound_eq_binEntropyTwo_linear`: certified pure-integer lower bounds
  for rational binary-entropy evaluations and positive-coefficient decomposition of `wBound`.
* `Papers.arxiv_2610_03851.obstructionX`, `Papers.arxiv_2610_03851.obstructionY`,
  `Papers.arxiv_2610_03851.obstructionWeight`, `Papers.arxiv_2610_03851.obstructionMeasure`:
  explicit symmetric eight-atom rational Borel probability measure on `ℝ × ℝ`.
* `Papers.arxiv_2610_03851.support_obstructionMeasure_subset_interior_marginalDomain`,
  `Papers.arxiv_2610_03851.integral_qBound_obstructionMeasure_gt`,
  `Papers.arxiv_2610_03851.integral_wBound_obstructionMeasure_gt`,
  `Papers.arxiv_2610_03851.exists_obstruction_measure`: strict interior support containment and
  certified `10⁻⁵`-margin integral lower bounds for `qBound` and all `wBound lam tau`.
* `Papers.arxiv_2610_03851.not_forall_convex_comb_le_logb_muMinus`,
  `Papers.arxiv_2610_03851.not_forall_convex_comb_le_logb_of_le_muMinus`: impossibility of
  bounding any finite convex combination of `qBound` and `wBound` potentials by
  `Real.logb 2 muMinus` (or `Real.logb 2 rho` for `1 < rho ≤ muMinus`) on `marginalDomain`.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 4, Remark 4.4: `not_forall_convex_comb_le_logb_muMinus`,
  `not_forall_convex_comb_le_logb_of_le_muMinus`.
* Appendix A, Lemma A.1: `paramSupport`,
  `exists_mem_paramSupport_isMinOn_integral_wBound`,
  `forall_integral_wBound_gt_of_paramSupport`.
* Appendix A, Proposition A.2 (, `\eqref{eq:obstruction}`):
  `obstructionX`, `obstructionY`, `obstructionWeight`, `obstructionMeasure`,
  `support_obstructionMeasure_subset_interior_marginalDomain`,
  `integral_qBound_obstructionMeasure_gt`, `integral_wBound_obstructionMeasure_gt`,
  `exists_obstruction_measure`, `integral_convex_comb_obstructionMeasure_gt`,
  `not_forall_convex_comb_le_logb_muMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Parameter Support Set and Finite-Support Bochner Integration -/

section FiniteSupportMeasure

/-- Finite candidate parameter set
`S_ν = {0, 1} ∪ {x : (x, y) ∈ supp ν} ∪ {y : (x, y) ∈ supp ν}` associated with a Borel measure
`ν` on `ℝ × ℝ`. -/
def paramSupport (ν : Measure (ℝ × ℝ)) : Set ℝ :=
  ({0, 1} : Set ℝ) ∪ (Prod.fst '' Measure.support ν) ∪ (Prod.snd '' Measure.support ν)

/-- Definitional unfolding of `paramSupport`. -/
theorem paramSupport_def (ν : Measure (ℝ × ℝ)) :
    paramSupport ν =
      ({0, 1} : Set ℝ) ∪ (Prod.fst '' Measure.support ν) ∪ (Prod.snd '' Measure.support ν) := by rfl

/-- Characterization of membership in `paramSupport ν`. -/
@[simp, grind =] theorem mem_paramSupport {ν : Measure (ℝ × ℝ)} {z : ℝ} :
    z ∈ paramSupport ν ↔
      (z = 0 ∨ z = 1) ∨ (∃ p ∈ Measure.support ν, p.1 = z) ∨
        (∃ p ∈ Measure.support ν, p.2 = z) := by
  simp [paramSupport_def, or_assoc]

/-- Zero always belongs to `paramSupport ν`. -/
theorem zero_mem_paramSupport (ν : Measure (ℝ × ℝ)) : (0 : ℝ) ∈ paramSupport ν := by
  simp

/-- One always belongs to `paramSupport ν`. -/
theorem one_mem_paramSupport (ν : Measure (ℝ × ℝ)) : (1 : ℝ) ∈ paramSupport ν := by
  simp

/-- First coordinates of points in `Measure.support ν` belong to `paramSupport ν`. -/
theorem fst_mem_paramSupport {ν : Measure (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ Measure.support ν) :
    p.1 ∈ paramSupport ν :=
  mem_paramSupport.mpr (Or.inr (Or.inl ⟨p, hp, rfl⟩))

/-- Second coordinates of points in `Measure.support ν` belong to `paramSupport ν`. -/
theorem snd_mem_paramSupport {ν : Measure (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ Measure.support ν) :
    p.2 ∈ paramSupport ν :=
  mem_paramSupport.mpr (Or.inr (Or.inr ⟨p, hp, rfl⟩))

/-- When `Measure.support ν` is finite, `paramSupport ν` is finite. -/
theorem finite_paramSupport {ν : Measure (ℝ × ℝ)} (hfin : (Measure.support ν).Finite) :
    (paramSupport ν).Finite := by
  rw [paramSupport_def]
  exact ((Set.finite_singleton (1 : ℝ)).insert 0 |>.union (hfin.image Prod.fst)).union
    (hfin.image Prod.snd)

/-- When `Measure.support ν ⊆ [0, 1] × [0, 1]`, every parameter in `paramSupport ν` lies in
`[0, 1]`. -/
theorem paramSupport_subset_Icc {ν : Measure (ℝ × ℝ)}
    (hsupp : Measure.support ν ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    paramSupport ν ⊆ Set.Icc 0 1 := by
  intro z hz
  rcases mem_paramSupport.mp hz with (rfl | rfl) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact (hsupp hp).1
  · exact (hsupp hp).2

/-- Every real-valued function on `ℝ × ℝ` is Bochner integrable with respect to any finite Borel
measure whose topological support is finite. -/
theorem integrable_of_finite_support {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (hfin : (Measure.support ν).Finite) (f : ℝ × ℝ → ℝ) :
    Integrable f ν := by
  have hrest : ν.restrict (hfin.toFinset : Set (ℝ × ℝ)) = ν := by
    rw [Set.Finite.coe_toFinset]
    exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  have hint : IntegrableOn f hfin.toFinset ν := IntegrableOn.finset
  rwa [IntegrableOn, hrest] at hint

/-- Bochner integration against a finite Borel measure on `ℝ × ℝ` with finite support reduces to
the finite weighted sum over `hfin.toFinset`. -/
theorem integral_eq_sum_of_finite_support {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (hfin : (Measure.support ν).Finite) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂ν = ∑ p ∈ hfin.toFinset, ν.real {p} * f p := by
  have hrest : ν.restrict (hfin.toFinset : Set (ℝ × ℝ)) = ν := by
    rw [Set.Finite.coe_toFinset]
    exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  calc
    ∫ p, f p ∂ν = ∫ p in (hfin.toFinset : Set (ℝ × ℝ)), f p ∂ν := by rw [hrest]
    _ = ∑ p ∈ hfin.toFinset, ν.real {p} * f p := by
      simpa [smul_eq_mul] using setIntegral_finset hfin.toFinset (IntegrableOn.finset (f := f))

/-- For a finitely supported Borel probability measure `ν` on `ℝ × ℝ`, the singleton weights over
`hfin.toFinset` sum to `1`. -/
theorem sum_measureReal_support_eq_one {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hfin : (Measure.support ν).Finite) :
    ∑ p ∈ hfin.toFinset, ν.real {p} = 1 := by
  have h := integral_eq_sum_of_finite_support hfin (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h.symm

/-- Upper bound `∫ p, f p ∂ν ≤ c` when `f p ≤ c` holds on `Measure.support ν` for a finitely
supported Borel probability measure `ν`. -/
theorem integral_le_of_forall_mem_support {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hfin : (Measure.support ν).Finite) {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hle : ∀ p ∈ Measure.support ν, f p ≤ c) :
    ∫ p, f p ∂ν ≤ c := by
  rw [integral_eq_sum_of_finite_support hfin]
  calc
    ∑ p ∈ hfin.toFinset, ν.real {p} * f p
      ≤ ∑ p ∈ hfin.toFinset, ν.real {p} * c :=
        Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_left (hle p ((Set.Finite.mem_toFinset hfin).mp hp))
            measureReal_nonneg
    _ = (∑ p ∈ hfin.toFinset, ν.real {p}) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [sum_measureReal_support_eq_one hfin, one_mul]

end FiniteSupportMeasure

/-! ### 2. Piecewise Linear-Fractional Parameter Reduction -/

section ParamReduction

private def AffineSeg (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, f ((1 - θ) * u + θ * v) = (1 - θ) * f u + θ * f v

private lemma affineSeg_const (c u v : ℝ) : AffineSeg (fun _ ↦ c) u v :=
  fun _ _ ↦ by ring

private lemma affineSeg_id (u v : ℝ) : AffineSeg (fun s ↦ s) u v :=
  fun _ _ ↦ by ring

private lemma affineSeg_add {f g : ℝ → ℝ} {u v : ℝ} (hf : AffineSeg f u v)
    (hg : AffineSeg g u v) : AffineSeg (fun s ↦ f s + g s) u v :=
  fun θ hθ ↦ by dsimp only; rw [hf θ hθ, hg θ hθ]; ring

private lemma affineSeg_sub {f g : ℝ → ℝ} {u v : ℝ} (hf : AffineSeg f u v)
    (hg : AffineSeg g u v) : AffineSeg (fun s ↦ f s - g s) u v :=
  fun θ hθ ↦ by dsimp only; rw [hf θ hθ, hg θ hθ]; ring

private lemma affineSeg_const_mul {f : ℝ → ℝ} {u v : ℝ} (c : ℝ) (hf : AffineSeg f u v) :
    AffineSeg (fun s ↦ c * f s) u v :=
  fun θ hθ ↦ by dsimp only; rw [hf θ hθ]; ring

private lemma affineSeg_mul_const {f : ℝ → ℝ} {u v : ℝ} (c : ℝ) (hf : AffineSeg f u v) :
    AffineSeg (fun s ↦ f s * c) u v :=
  fun θ hθ ↦ by dsimp only; rw [hf θ hθ]; ring

private lemma affineSeg_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u v : ℝ}
    (hf : ∀ i ∈ s, AffineSeg (f i) u v) :
    AffineSeg (fun x ↦ ∑ i ∈ s, f i x) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affineSeg_const 0 u v
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact affineSeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma affineSeg_posPart_sub_right {u v z : ℝ} (_huv : u ≤ v) (hz : z ∉ Set.Ioo u v) :
    AffineSeg (fun s ↦ (s - z)⁺) u v := by
  intro θ hθ
  dsimp only
  have hmid : (1 - θ) * u + θ * v ∈ Set.Icc u v :=
    ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  have hsplit : z ≤ u ∨ v ≤ z := by
    by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
  rcases hsplit with hzu | hvz
  · rw [posPart_eq_self.mpr (by linarith [hmid.1]), posPart_eq_self.mpr (by linarith),
      posPart_eq_self.mpr (by linarith)]; ring
  · rw [posPart_eq_zero.mpr (by linarith [hmid.2]), posPart_eq_zero.mpr (by linarith),
      posPart_eq_zero.mpr (by linarith)]; ring

private lemma affineSeg_posPart_sub_left {u v z : ℝ} (_huv : u ≤ v) (hz : z ∉ Set.Ioo u v) :
    AffineSeg (fun s ↦ (z - s)⁺) u v := by
  intro θ hθ
  dsimp only
  have hmid : (1 - θ) * u + θ * v ∈ Set.Icc u v :=
    ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  have hsplit : z ≤ u ∨ v ≤ z := by
    by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
  rcases hsplit with hzu | hvz
  · rw [posPart_eq_zero.mpr (by linarith [hmid.1]), posPart_eq_zero.mpr (by linarith),
      posPart_eq_zero.mpr (by linarith)]; ring
  · rw [posPart_eq_self.mpr (by linarith [hmid.2]), posPart_eq_self.mpr (by linarith),
      posPart_eq_self.mpr (by linarith)]; ring

private lemma min_div_le_of_affineSeg {N D : ℝ → ℝ} {u v s : ℝ}
    (hs : s ∈ Set.Icc u v) (hN : AffineSeg N u v) (hD : AffineSeg D u v)
    (hDu : 0 < D u) (hDv : 0 < D v) :
    min (N u / D u) (N v / D v) ≤ N s / D s := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with rfl | huv
  · rw [le_antisymm hs.2 hs.1]; exact min_le_left _ _
  · set θ : ℝ := (s - u) / (v - u)
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs.1) hvu.le, (div_le_one hvu).mpr (by linarith [hs.2])⟩
    have hcomb : (1 - θ) * u + θ * v = s := by
      dsimp only [θ]; field_simp [hvu.ne']; ring
    set m : ℝ := min (N u / D u) (N v / D v)
    have hmu : m * D u ≤ N u := (le_div_iff₀ hDu).mp (min_le_left _ _)
    have hmv : m * D v ≤ N v := (le_div_iff₀ hDv).mp (min_le_right _ _)
    have hNs : N s = (1 - θ) * N u + θ * N v := by rw [← hcomb, hN θ hθ]
    have hDs : D s = (1 - θ) * D u + θ * D v := by rw [← hcomb, hD θ hθ]
    have hDs_pos : 0 < D s := by
      rcases eq_or_lt_of_le hθ.1 with h0 | hθ0
      · rw [hDs, ← h0]; linarith
      · have h1 : 0 ≤ (1 - θ) * D u := mul_nonneg (sub_nonneg.mpr hθ.2) hDu.le
        have h2 : 0 < θ * D v := mul_pos hθ0 hDv
        linarith
    have hgap1 : 0 ≤ (1 - θ) * (N u - m * D u) :=
      mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hmu)
    have hgap2 : 0 ≤ θ * (N v - m * D v) := mul_nonneg hθ.1 (sub_nonneg.mpr hmv)
    have hlin : N s - m * D s = (1 - θ) * (N u - m * D u) + θ * (N v - m * D v) := by
      rw [hNs, hDs]; ring
    exact (le_div_iff₀ hDs_pos).mpr (by linarith)

private lemma exists_mem_Icc_min_div_of_breakpoints (T : Finset ℝ) (N D : ℝ → ℝ)
    (haffN : ∀ u v : ℝ, u ≤ v → (∀ z ∈ T, z ∉ Set.Ioo u v) → AffineSeg N u v)
    (haffD : ∀ u v : ℝ, u ≤ v → (∀ z ∈ T, z ∉ Set.Ioo u v) → AffineSeg D u v) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → a ∈ T → b ∈ T →
      (T.filter fun z ↦ a < z ∧ z < b).card ≤ n →
      (∀ x ∈ Set.Icc a b, 0 < D x) →
      ∀ s ∈ Set.Icc a b, ∃ t ∈ T, t ∈ Set.Icc a b ∧ N t / D t ≤ N s / D s := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b hab ha hb hcard hDpos s hs
    have hempty : T.filter (fun z ↦ a < z ∧ z < b) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hno : ∀ z ∈ T, z ∉ Set.Ioo a b := fun z hz hmem ↦ by
      have hzf : z ∈ T.filter (fun w ↦ a < w ∧ w < b) := Finset.mem_filter.mpr ⟨hz, hmem⟩
      rw [hempty] at hzf; exact Finset.notMem_empty z hzf
    have hle := min_div_le_of_affineSeg hs (haffN a b hab hno) (haffD a b hab hno)
      (hDpos a ⟨le_rfl, hab⟩) (hDpos b ⟨hab, le_rfl⟩)
    rcases min_cases (N a / D a) (N b / D b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact ⟨a, ha, ⟨le_rfl, hab⟩, hmin ▸ hle⟩
    · exact ⟨b, hb, ⟨hab, le_rfl⟩, hmin ▸ hle⟩
  | succ n ih =>
    intro a b hab ha hb hcard hDpos s hs
    set F := T.filter fun z ↦ a < z ∧ z < b
    by_cases hF : F.Nonempty
    · obtain ⟨m, hmF⟩ := hF
      obtain ⟨hmT, ham, hmb⟩ := Finset.mem_filter.mp hmF
      rcases le_total s m with hsm | hms
      · have hssub : T.filter (fun z ↦ a < z ∧ z < m) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hzT, haz, hzm⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzT, haz, hzm.trans hmb⟩
          · have hm' : m ∈ T.filter (fun z ↦ a < z ∧ z < m) := heq ▸ hmF
            exact (Finset.mem_filter.mp hm').2.2.false
        have hlt : (T.filter fun z ↦ a < z ∧ z < m).card ≤ n :=
          Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
        obtain ⟨t, htT, htI, htle⟩ := ih a m ham.le ha hmT hlt
          (fun x hx ↦ hDpos x ⟨hx.1, hx.2.trans hmb.le⟩) s ⟨hs.1, hsm⟩
        exact ⟨t, htT, ⟨htI.1, htI.2.trans hmb.le⟩, htle⟩
      · have hssub : T.filter (fun z ↦ m < z ∧ z < b) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hzT, hmz, hzb⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzT, ham.trans hmz, hzb⟩
          · have hm' : m ∈ T.filter (fun z ↦ m < z ∧ z < b) := heq ▸ hmF
            exact (Finset.mem_filter.mp hm').2.1.false
        have hlt : (T.filter fun z ↦ m < z ∧ z < b).card ≤ n :=
          Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
        obtain ⟨t, htT, htI, htle⟩ := ih m b hmb.le hmT hb hlt
          (fun x hx ↦ hDpos x ⟨ham.le.trans hx.1, hx.2⟩) s ⟨hms, hs.2⟩
        exact ⟨t, htT, ⟨ham.le.trans htI.1, htI.2⟩, htle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      exact ih a b hab ha hb (by simp [F, hF]) hDpos s hs

private def numLam (tau x y lam : ℝ) : ℝ :=
  binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) +
    (lam - x)⁺ * binEntropyTwo y + (lam - y)⁺ * binEntropyTwo x -
    (x - lam)⁺ * gEnt x y - (y - lam)⁺ * gEnt y x +
    (tau - lam) * (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))) +
    (1 - x) * binEntropyTwo y * ((tau - x)⁺ - (lam - x)⁺) +
    (1 - y) * binEntropyTwo x * ((tau - y)⁺ - (lam - y)⁺)

private lemma wBound_eq_numLam_div {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau) (x y : ℝ) :
    wBound lam tau x y = numLam tau x y lam / (1 + 2 * tau - lam) := by
  rw [wBound_def, one_add_mul_vHat hlam, posPart_sub_max_eq htau, posPart_sub_max_eq htau]
  rfl

private def numTau (lam x y tau : ℝ) : ℝ :=
  (1 + lam) * vHat lam x y +
    (tau - lam) * (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))) +
    (1 - x) * binEntropyTwo y * (tau - max lam x)⁺ +
    (1 - y) * binEntropyTwo x * (tau - max lam y)⁺

private lemma wBound_eq_numTau_div (lam tau x y : ℝ) :
    wBound lam tau x y = numTau lam x y tau / (1 + 2 * tau - lam) := by
  rw [wBound_def]
  rfl

private def numDiag (x y t : ℝ) : ℝ :=
  binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) +
    (t - x)⁺ * binEntropyTwo y + (t - y)⁺ * binEntropyTwo x -
    (x - t)⁺ * gEnt x y - (y - t)⁺ * gEnt y x

private lemma wBound_self_eq_numDiag_div {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    wBound t t x y = numDiag x y t / (1 + t) := by
  rw [wBound_self ht, vHat_def]
  rfl

private lemma step_vary_lam {s : Finset (ℝ × ℝ)} {S₀ : Finset ℝ} (w : ℝ × ℝ → ℝ)
    (h0 : (0 : ℝ) ∈ S₀) (hx : ∀ p ∈ s, p.1 ∈ S₀) (hy : ∀ p ∈ s, p.2 ∈ S₀)
    {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau) :
    ∃ lam₁ ∈ insert tau S₀, lam₁ ∈ Set.Icc 0 tau ∧
      ∑ p ∈ s, w p * wBound lam₁ tau p.1 p.2 ≤ ∑ p ∈ s, w p * wBound lam tau p.1 p.2 := by
  classical
  set T₁ := insert tau S₀
  set N : ℝ → ℝ := fun l ↦ ∑ p ∈ s, w p * numLam tau p.1 p.2 l
  set D : ℝ → ℝ := fun l ↦ 1 + 2 * tau - l
  have haffN : ∀ u v : ℝ, u ≤ v → (∀ z ∈ T₁, z ∉ Set.Ioo u v) → AffineSeg N u v := by
    intro u v huv hno
    refine affineSeg_sum s fun p hp ↦ affineSeg_const_mul (w p) ?_
    have hxno : p.1 ∉ Set.Ioo u v := hno p.1 (Finset.mem_insert_of_mem (hx p hp))
    have hyno : p.2 ∉ Set.Ioo u v := hno p.2 (Finset.mem_insert_of_mem (hy p hp))
    have hlx := affineSeg_posPart_sub_right huv hxno
    have hly := affineSeg_posPart_sub_right huv hyno
    have hxl := affineSeg_posPart_sub_left huv hxno
    have hyl := affineSeg_posPart_sub_left huv hyno
    have hlin := affineSeg_sub (affineSeg_const tau u v) (affineSeg_id u v)
    exact affineSeg_add
      (affineSeg_add
        (affineSeg_add
          (affineSeg_sub
            (affineSeg_sub
              (affineSeg_add
                (affineSeg_add (affineSeg_const _ u v) (affineSeg_mul_const _ hlx))
                (affineSeg_mul_const _ hly))
              (affineSeg_mul_const _ hxl))
            (affineSeg_mul_const _ hyl))
          (affineSeg_mul_const _ hlin))
        (affineSeg_const_mul _ (affineSeg_sub (affineSeg_const _ u v) hlx)))
      (affineSeg_const_mul _ (affineSeg_sub (affineSeg_const _ u v) hly))
  have haffD : ∀ u v : ℝ, u ≤ v → (∀ z ∈ T₁, z ∉ Set.Ioo u v) → AffineSeg D u v :=
    fun u v _ _ ↦ affineSeg_sub (affineSeg_const (1 + 2 * tau) u v) (affineSeg_id u v)
  have heq : ∀ l ∈ Set.Icc (0 : ℝ) tau,
      ∑ p ∈ s, w p * wBound l tau p.1 p.2 = N l / D l := fun l hl ↦ by
    simp_rw [wBound_eq_numLam_div hl.1 hl.2, ← mul_div_assoc, ← Finset.sum_div]; rfl
  obtain ⟨lam₁, hmem, hIcc, hle⟩ := exists_mem_Icc_min_div_of_breakpoints T₁ N D haffN haffD
    (T₁.filter fun z ↦ 0 < z ∧ z < tau).card 0 tau (hlam.trans htau)
    (Finset.mem_insert_of_mem h0) (Finset.mem_insert_self tau S₀) le_rfl
    (fun x hx ↦ by dsimp only [D]; linarith [hx.1, hx.2]) lam ⟨hlam, htau⟩
  exact ⟨lam₁, hmem, hIcc, by rwa [heq lam₁ hIcc, heq lam ⟨hlam, htau⟩]⟩

private lemma step_vary_tau {s : Finset (ℝ × ℝ)} {S₀ : Finset ℝ} (w : ℝ × ℝ → ℝ)
    (h1 : (1 : ℝ) ∈ S₀) (hx : ∀ p ∈ s, p.1 ∈ S₀) (hy : ∀ p ∈ s, p.2 ∈ S₀)
    {lam₁ tau : ℝ} (hlam₁S : lam₁ ∈ S₀) (hlam₁0 : 0 ≤ lam₁) (htau : tau ∈ Set.Icc lam₁ 1) :
    ∃ tau₁ ∈ S₀, tau₁ ∈ Set.Icc lam₁ 1 ∧
      ∑ p ∈ s, w p * wBound lam₁ tau₁ p.1 p.2 ≤ ∑ p ∈ s, w p * wBound lam₁ tau p.1 p.2 := by
  classical
  set N : ℝ → ℝ := fun t ↦ ∑ p ∈ s, w p * numTau lam₁ p.1 p.2 t
  set D : ℝ → ℝ := fun t ↦ 1 + 2 * t - lam₁
  have hmax : ∀ z ∈ S₀, max lam₁ z ∈ S₀ := fun z hz ↦ by
    rcases max_choice lam₁ z with h | h <;> simp [h, hlam₁S, hz]
  have haffN : ∀ u v : ℝ, u ≤ v → (∀ z ∈ S₀, z ∉ Set.Ioo u v) → AffineSeg N u v := by
    intro u v huv hno
    refine affineSeg_sum s fun p hp ↦ affineSeg_const_mul (w p) ?_
    have hxno : max lam₁ p.1 ∉ Set.Ioo u v := hno _ (hmax p.1 (hx p hp))
    have hyno : max lam₁ p.2 ∉ Set.Ioo u v := hno _ (hmax p.2 (hy p hp))
    exact affineSeg_add
      (affineSeg_add
        (affineSeg_add (affineSeg_const _ u v)
          (affineSeg_mul_const _ (affineSeg_sub (affineSeg_id u v) (affineSeg_const lam₁ u v))))
        (affineSeg_const_mul _ (affineSeg_posPart_sub_right huv hxno)))
      (affineSeg_const_mul _ (affineSeg_posPart_sub_right huv hyno))
  have haffD : ∀ u v : ℝ, u ≤ v → (∀ z ∈ S₀, z ∉ Set.Ioo u v) → AffineSeg D u v :=
    fun u v _ _ ↦ affineSeg_sub
      (affineSeg_add (affineSeg_const 1 u v) (affineSeg_const_mul 2 (affineSeg_id u v)))
      (affineSeg_const lam₁ u v)
  have heq : ∀ t : ℝ, ∑ p ∈ s, w p * wBound lam₁ t p.1 p.2 = N t / D t := fun t ↦ by
    simp_rw [wBound_eq_numTau_div, ← mul_div_assoc, ← Finset.sum_div]; rfl
  obtain ⟨tau₁, hmem, hIcc, hle⟩ := exists_mem_Icc_min_div_of_breakpoints S₀ N D haffN haffD
    (S₀.filter fun z ↦ lam₁ < z ∧ z < 1).card lam₁ 1 (htau.1.trans htau.2) hlam₁S h1 le_rfl
    (fun x hx ↦ by dsimp only [D]; linarith [hlam₁0, hx.1]) tau htau
  exact ⟨tau₁, hmem, hIcc, by rwa [heq tau₁, heq tau]⟩

private lemma step_vary_diag {s : Finset (ℝ × ℝ)} {S₀ : Finset ℝ} (w : ℝ × ℝ → ℝ)
    (h0 : (0 : ℝ) ∈ S₀) (h1 : (1 : ℝ) ∈ S₀)
    (hx : ∀ p ∈ s, p.1 ∈ S₀) (hy : ∀ p ∈ s, p.2 ∈ S₀)
    {tau : ℝ} (htau : tau ∈ Set.Icc 0 1) :
    ∃ tau₁ ∈ S₀, tau₁ ∈ Set.Icc 0 1 ∧
      ∑ p ∈ s, w p * wBound tau₁ tau₁ p.1 p.2 ≤ ∑ p ∈ s, w p * wBound tau tau p.1 p.2 := by
  classical
  set N : ℝ → ℝ := fun t ↦ ∑ p ∈ s, w p * numDiag p.1 p.2 t
  set D : ℝ → ℝ := fun t ↦ 1 + t
  have haffN : ∀ u v : ℝ, u ≤ v → (∀ z ∈ S₀, z ∉ Set.Ioo u v) → AffineSeg N u v := by
    intro u v huv hno
    refine affineSeg_sum s fun p hp ↦ affineSeg_const_mul (w p) ?_
    have hxno : p.1 ∉ Set.Ioo u v := hno p.1 (hx p hp)
    have hyno : p.2 ∉ Set.Ioo u v := hno p.2 (hy p hp)
    exact affineSeg_sub
      (affineSeg_sub
        (affineSeg_add
          (affineSeg_add (affineSeg_const _ u v)
            (affineSeg_mul_const _ (affineSeg_posPart_sub_right huv hxno)))
          (affineSeg_mul_const _ (affineSeg_posPart_sub_right huv hyno)))
        (affineSeg_mul_const _ (affineSeg_posPart_sub_left huv hxno)))
      (affineSeg_mul_const _ (affineSeg_posPart_sub_left huv hyno))
  have haffD : ∀ u v : ℝ, u ≤ v → (∀ z ∈ S₀, z ∉ Set.Ioo u v) → AffineSeg D u v :=
    fun u v _ _ ↦ affineSeg_add (affineSeg_const 1 u v) (affineSeg_id u v)
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ p ∈ s, w p * wBound t t p.1 p.2 = N t / D t := fun t ht ↦ by
    simp_rw [wBound_self_eq_numDiag_div ht.1, ← mul_div_assoc, ← Finset.sum_div]; rfl
  obtain ⟨tau₁, hmem, hIcc, hle⟩ := exists_mem_Icc_min_div_of_breakpoints S₀ N D haffN haffD
    (S₀.filter fun z ↦ 0 < z ∧ z < 1).card 0 1 zero_le_one h0 h1 le_rfl
    (fun x hx ↦ by dsimp only [D]; linarith [hx.1]) tau htau
  exact ⟨tau₁, hmem, hIcc, by rwa [heq tau₁ hIcc, heq tau htau]⟩

/-- For any finitely supported Borel probability measure `ν` supported in `[0, 1] × [0, 1]`, the
integral `∫ p, wBound lam tau p.1 p.2 ∂ν` over `{q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}`
attains its minimum at a parameter pair `(lam, tau)` with both coordinates in `paramSupport ν`. -/
theorem exists_mem_paramSupport_isMinOn_integral_wBound (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] (hfin : (Measure.support ν).Finite)
    (hsupp : Measure.support ν ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    ∃ lam ∈ paramSupport ν, ∃ tau ∈ paramSupport ν,
      0 ≤ lam ∧ lam ≤ tau ∧ tau ≤ 1 ∧
        IsMinOn (fun q : ℝ × ℝ ↦ ∫ p, wBound q.1 q.2 p.1 p.2 ∂ν)
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} (lam, tau) := by
  classical
  set s := hfin.toFinset
  set S₀ := (finite_paramSupport hfin).toFinset
  have hmemS₀ : ∀ {z : ℝ}, z ∈ S₀ ↔ z ∈ paramSupport ν := fun {z} ↦
    Set.Finite.mem_toFinset (finite_paramSupport hfin)
  have h0S : (0 : ℝ) ∈ S₀ := hmemS₀.mpr (zero_mem_paramSupport ν)
  have h1S : (1 : ℝ) ∈ S₀ := hmemS₀.mpr (one_mem_paramSupport ν)
  have hxS : ∀ p ∈ s, p.1 ∈ S₀ := fun p hp ↦
    hmemS₀.mpr (fst_mem_paramSupport ((Set.Finite.mem_toFinset hfin).mp hp))
  have hyS : ∀ p ∈ s, p.2 ∈ S₀ := fun p hp ↦
    hmemS₀.mpr (snd_mem_paramSupport ((Set.Finite.mem_toFinset hfin).mp hp))
  set F : ℝ × ℝ → ℝ := fun q ↦ ∫ p, wBound q.1 q.2 p.1 p.2 ∂ν
  have hFeq : ∀ l t : ℝ, F (l, t) = ∑ p ∈ s, ν.real {p} * wBound l t p.1 p.2 :=
    fun l t ↦ integral_eq_sum_of_finite_support hfin _
  set cand : Finset (ℝ × ℝ) := (S₀ ×ˢ S₀).filter fun q ↦ q.1 ≤ q.2
  have hcand_ne : cand.Nonempty :=
    ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0S, h0S⟩, le_rfl⟩⟩
  obtain ⟨⟨lam₀, tau₀⟩, hmem_cand, hmin_cand⟩ := Finset.exists_min_image cand F hcand_ne
  obtain ⟨hprod₀, hle₀⟩ := Finset.mem_filter.mp hmem_cand
  obtain ⟨hlam₀S, htau₀S⟩ := Finset.mem_product.mp hprod₀
  have hlam₀P : lam₀ ∈ paramSupport ν := hmemS₀.mp hlam₀S
  have htau₀P : tau₀ ∈ paramSupport ν := hmemS₀.mp htau₀S
  have hlam₀I : lam₀ ∈ Set.Icc 0 1 := paramSupport_subset_Icc hsupp hlam₀P
  have htau₀I : tau₀ ∈ Set.Icc 0 1 := paramSupport_subset_Icc hsupp htau₀P
  refine ⟨lam₀, hlam₀P, tau₀, htau₀P, hlam₀I.1, hle₀, htau₀I.2, ?_⟩
  rw [isMinOn_iff]
  rintro ⟨lam, tau⟩ ⟨hlam, htau, htau1⟩
  obtain ⟨lam₁, hlam₁_ins, hlam₁I, hstep1⟩ :=
    step_vary_lam (fun p ↦ ν.real {p}) h0S hxS hyS hlam htau
  rcases Finset.mem_insert.mp hlam₁_ins with heq_tau | hlam₁S
  · subst lam₁
    obtain ⟨tau₁, htau₁S, _, hstep2⟩ :=
      step_vary_diag (fun p ↦ ν.real {p}) h0S h1S hxS hyS ⟨hlam.trans htau, htau1⟩
    have hmem₁ : (tau₁, tau₁) ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htau₁S, htau₁S⟩, le_rfl⟩
    calc
      F (lam₀, tau₀) ≤ F (tau₁, tau₁) := hmin_cand (tau₁, tau₁) hmem₁
      _ ≤ F (lam, tau) := by rw [hFeq, hFeq]; exact hstep2.trans hstep1
  · obtain ⟨tau₁, htau₁S, htau₁I, hstep2⟩ :=
      step_vary_tau (fun p ↦ ν.real {p}) h1S hxS hyS hlam₁S hlam₁I.1 ⟨hlam₁I.2, htau1⟩
    have hmem₁ : (lam₁, tau₁) ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlam₁S, htau₁S⟩, htau₁I.1⟩
    calc
      F (lam₀, tau₀) ≤ F (lam₁, tau₁) := hmin_cand (lam₁, tau₁) hmem₁
      _ ≤ F (lam, tau) := by rw [hFeq, hFeq]; exact hstep2.trans hstep1

/-- If `c < ∫ p, wBound lam tau p.1 p.2 ∂ν` holds for all ordered pairs `lam, tau ∈ paramSupport ν`
with `lam ≤ tau`, then it holds throughout the entire parameter triangle `0 ≤ lam ≤ tau ≤ 1`. -/
theorem forall_integral_wBound_gt_of_paramSupport (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] (hfin : (Measure.support ν).Finite)
    (hsupp : Measure.support ν ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1) {c : ℝ}
    (hgt : ∀ lam ∈ paramSupport ν, ∀ tau ∈ paramSupport ν, lam ≤ tau →
      c < ∫ p, wBound lam tau p.1 p.2 ∂ν)
    {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau) (htau1 : tau ≤ 1) :
    c < ∫ p, wBound lam tau p.1 p.2 ∂ν := by
  obtain ⟨lam₀, hlam₀, tau₀, htau₀, _, hle₀, _, hmin⟩ :=
    exists_mem_paramSupport_isMinOn_integral_wBound ν hfin hsupp
  exact (hgt lam₀ hlam₀ tau₀ htau₀ hle₀).trans_le
    (isMinOn_iff.mp hmin (lam, tau) ⟨hlam, htau, htau1⟩)

end ParamReduction

/-! ### 3. Certified Binary-Entropy Lower Bound and Explicit Obstruction Measure -/

section ObstructionMeasure

/-- Certified pure-integer lower bound for `binEntropyTwo (p / q)` scaled by `logScale`
when `0 < p < q`. -/
def certBinEntLower (p q : ℕ) : ℤ :=
  if p = 0 ∨ q ≤ p then 0
  else ((p : ℤ) * certLog2Lower q p + ((q - p : ℕ) : ℤ) * certLog2Lower q (q - p)) / (q : ℤ)

/-- Definitional unfolding of `certBinEntLower`. -/
theorem certBinEntLower_def (p q : ℕ) :
    certBinEntLower p q =
      if p = 0 ∨ q ≤ p then 0
      else ((p : ℤ) * certLog2Lower q p + ((q - p : ℕ) : ℤ) * certLog2Lower q (q - p)) /
        (q : ℤ) := by rfl

/-- Soundness `(certBinEntLower p q : ℝ) / logScale ≤ binEntropyTwo (p / q)` for all naturals
`0 < p < q`. -/
theorem certBinEntLower_le {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    (certBinEntLower p q : ℝ) / (logScale : ℝ) ≤ binEntropyTwo ((p : ℝ) / (q : ℝ)) := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := Nat.sub_pos_of_lt hpq
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqpR : (0 : ℝ) < ((q - p : ℕ) : ℝ) := Nat.cast_pos.mpr hqp
  have hlsR : (0 : ℝ) < (logScale : ℝ) := Nat.cast_pos.mpr logScale_pos
  have ht : (p : ℝ) / (q : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hpR hqR, (div_lt_one hqR).mpr (Nat.cast_lt.mpr hpq)⟩
  have hsub : 1 - (p : ℝ) / (q : ℝ) = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hpq.le]; field_simp [hqR.ne']
  have hbin : binEntropyTwo ((p : ℝ) / (q : ℝ)) =
      ((p : ℝ) / q) * Real.logb 2 ((q : ℝ) / p) +
        (((q - p : ℕ) : ℝ) / q) * Real.logb 2 ((q : ℝ) / ((q - p : ℕ) : ℝ)) := by
    have h1 : Real.logb 2 ((q : ℝ) / p) = -Real.logb 2 ((p : ℝ) / q) := by
      rw [← inv_div, Real.logb_inv]
    have h2 : Real.logb 2 ((q : ℝ) / ((q - p : ℕ) : ℝ)) = -Real.logb 2 (((q - p : ℕ) : ℝ) / q) := by
      rw [← inv_div, Real.logb_inv]
    rw [binEntropyTwo_eq_neg_mul_logb ht, hsub, h1, h2]; ring
  have hlo1 := certLog2Lower_le hq hp
  have hlo2 := certLog2Lower_le hq hqp
  have hcond : ¬(p = 0 ∨ q ≤ p) := by omega
  rw [certBinEntLower_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h), hbin]
  set num : ℤ := (p : ℤ) * certLog2Lower q p + ((q - p : ℕ) : ℤ) * certLog2Lower q (q - p)
  have hfl : ((num / (q : ℤ) : ℤ) : ℝ) / (logScale : ℝ) ≤
      (num : ℝ) / ((q : ℝ) * (logScale : ℝ)) := by
    rw [div_le_div_iff₀ hlsR (mul_pos hqR hlsR)]
    have hed : ((num / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) ≤ (num : ℝ) := by
      exact_mod_cast Int.ediv_mul_le num (Int.natCast_pos.mpr hq).ne'
    nlinarith
  refine hfl.trans ?_
  have hsplit : (num : ℝ) / ((q : ℝ) * (logScale : ℝ)) =
      ((p : ℝ) / q) * ((certLog2Lower q p : ℝ) / logScale) +
        (((q - p : ℕ) : ℝ) / q) * ((certLog2Lower q (q - p) : ℝ) / logScale) := by
    dsimp only [num]; push_cast; field_simp [hqR.ne', hlsR.ne']
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left hlo1 (div_pos hpR hqR).le)
    (mul_le_mul_of_nonneg_left hlo2 (div_pos hqpR hqR).le)

/-- Positive-coefficient expansion of `wBound lam tau x y` (for `0 ≤ lam`) in terms of
`binEntropyTwo x`, `binEntropyTwo y`, `binEntropyTwo (x * (1 - y))`, and
`binEntropyTwo (y * (1 - x))`. -/
theorem wBound_eq_binEntropyTwo_linear {lam : ℝ} (hlam : 0 ≤ lam) (tau x y : ℝ) :
    wBound lam tau x y =
      (((lam - y)⁺ + (x - lam)⁺ * (1 - y) +
          (1 - y) * (tau - max lam y)⁺) * binEntropyTwo x +
        ((lam - x)⁺ + (y - lam)⁺ * (1 - x) +
          (1 - x) * (tau - max lam x)⁺) * binEntropyTwo y +
        (1 - (x - lam)⁺ + (tau - lam)) * binEntropyTwo (x * (1 - y)) +
        (1 - (y - lam)⁺ + (tau - lam)) * binEntropyTwo (y * (1 - x))) /
        (1 + 2 * tau - lam) := by
  rw [wBound_def, one_add_mul_vHat hlam, gEnt_def, gEnt_def]; ring

/-- First coordinates `x_1, x_2, x_3, x_4` of the support pairs in Costa's obstruction measure. -/
def obstructionX : Fin 4 → ℝ :=
  ![2619177 / 10000000, 330333 / 1250000, 33003 / 100000, 57 / 200]

/-- Definitional unfolding of `obstructionX`. -/
theorem obstructionX_def :
    obstructionX = ![2619177 / 10000000, 330333 / 1250000, 33003 / 100000, 57 / 200] := by rfl

/-- Second coordinates `y_1, y_2, y_3, y_4` of the support pairs in Costa's obstruction measure. -/
def obstructionY : Fin 4 → ℝ :=
  ![3949887 / 10000000, 3930573 / 10000000, 833701 / 2500000, 3932489 / 10000000]

/-- Definitional unfolding of `obstructionY`. -/
theorem obstructionY_def :
    obstructionY =
      ![3949887 / 10000000, 3930573 / 10000000, 833701 / 2500000, 3932489 / 10000000] := by rfl

/-- Rational pair weights `v_1, v_2, v_3, v_4` summing to `1` in Costa's obstruction measure. -/
def obstructionWeight : Fin 4 → ℝ :=
  ![142569 / 500000, 1499169 / 10000000, 2086751 / 10000000, 35627 / 100000]

/-- Definitional unfolding of `obstructionWeight`. -/
theorem obstructionWeight_def :
    obstructionWeight =
      ![142569 / 500000, 1499169 / 10000000, 2086751 / 10000000, 35627 / 100000] := by rfl

/-- Positivity `0 < obstructionWeight i` for every `i : Fin 4`. -/
theorem obstructionWeight_pos (i : Fin 4) : 0 < obstructionWeight i := by
  fin_cases i <;> norm_num [obstructionWeight_def]

/-- Normalization `∑ i : Fin 4, obstructionWeight i = 1`. -/
theorem sum_obstructionWeight : ∑ i : Fin 4, obstructionWeight i = 1 := by
  rw [Fin.sum_univ_four]; norm_num [obstructionWeight_def]

/-- Explicit symmetric rational Borel probability measure
`ν = ∑ i, (v_i / 2) • (δ_{(x_i, y_i)} + δ_{(y_i, x_i)})` on `ℝ × ℝ`. -/
def obstructionMeasure : Measure (ℝ × ℝ) :=
  ∑ i : Fin 4, ENNReal.ofReal (obstructionWeight i / 2) •
    (Measure.dirac (obstructionX i, obstructionY i) +
      Measure.dirac (obstructionY i, obstructionX i))

/-- Definitional unfolding of `obstructionMeasure`. -/
theorem obstructionMeasure_def :
    obstructionMeasure =
      ∑ i : Fin 4, ENNReal.ofReal (obstructionWeight i / 2) •
        (Measure.dirac (obstructionX i, obstructionY i) +
          Measure.dirac (obstructionY i, obstructionX i)) := by rfl

/-- `obstructionMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureObstructionMeasure : IsProbabilityMeasure obstructionMeasure where
  measure_univ := by
    rw [obstructionMeasure_def, sum_apply]
    have hterm : ∀ i : Fin 4,
        (ENNReal.ofReal (obstructionWeight i / 2) •
          (Measure.dirac (obstructionX i, obstructionY i) +
            Measure.dirac (obstructionY i, obstructionX i))) Set.univ =
          ENNReal.ofReal (obstructionWeight i) := fun i ↦ by
      have hw : 0 ≤ obstructionWeight i := (obstructionWeight_pos i).le
      simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (obstructionWeight_pos i).le,
      sum_obstructionWeight, ENNReal.ofReal_one]

/-- Coordinate-swap invariance `obstructionMeasure.map Prod.swap = obstructionMeasure`. -/
@[simp] theorem obstructionMeasure_map_swap :
    obstructionMeasure.map Prod.swap = obstructionMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, obstructionMeasure_def, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, add_apply,
    Measure.dirac_apply' _ (measurable_swap hs), Measure.dirac_apply' _ hs, smul_eq_mul]
  congr 1
  exact add_comm _ _

private lemma support_smul_dirac {c : ℝ≥0∞} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Measure.support (c • Measure.dirac p) = {p} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    have hmem : x ∈ ({p}ᶜ : Set (ℝ × ℝ)) := hne
    have hopen : IsOpen ({p}ᶜ : Set (ℝ × ℝ)) := isClosed_singleton.isOpen_compl
    have hzero : (c • Measure.dirac p) ({p}ᶜ : Set (ℝ × ℝ)) = 0 := by
      simp [Measure.dirac_apply' _ hopen.measurableSet, Set.mem_compl_iff]
    exact (Measure.subset_compl_support_of_isOpen hopen hzero hmem) hx
  · rintro rfl
    rw [Measure.support_eq_forall_isOpen]
    intro u hpu hu
    simp [Measure.dirac_apply' _ hu.measurableSet, hpu, pos_iff_ne_zero.mpr hc]

private lemma support_finset_sum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure (ℝ × ℝ)) :
    Measure.support (∑ i ∈ s, μ i) = ⋃ i ∈ s, Measure.support (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.support_add, ih]

/-- Explicit characterization of the eight-point support of `obstructionMeasure`. -/
theorem support_obstructionMeasure :
    Measure.support obstructionMeasure =
      ⋃ i : Fin 4,
        ({(obstructionX i, obstructionY i), (obstructionY i, obstructionX i)} : Set (ℝ × ℝ)) := by
  rw [obstructionMeasure_def, support_finset_sum_measure]
  ext p
  simp only [Set.mem_iUnion, Finset.mem_univ]
  refine exists_congr fun i ↦ ?_
  have hc : ENNReal.ofReal (obstructionWeight i / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (half_pos (obstructionWeight_pos i))).ne'
  rw [smul_add, Measure.support_add, support_smul_dirac hc, support_smul_dirac hc]
  simp [or_comm]

/-- `Measure.support obstructionMeasure` is finite. -/
theorem finite_support_obstructionMeasure : (Measure.support obstructionMeasure).Finite := by
  rw [support_obstructionMeasure]
  exact Set.finite_iUnion fun i ↦ (Set.finite_singleton _).insert _

/-- Every point in `Measure.support obstructionMeasure` has rational coordinates. -/
theorem obstructionMeasure_support_rat :
    ∀ p ∈ Measure.support obstructionMeasure, ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ)) := by
  intro p hp
  rw [support_obstructionMeasure, Set.mem_iUnion] at hp
  rcases hp with ⟨i, hp⟩
  have hQ : ∀ k : Fin 4, (∃ q : ℚ, obstructionX k = (q : ℝ)) ∧
      (∃ q : ℚ, obstructionY k = (q : ℝ)) := fun k ↦ by
    fin_cases k
    · exact ⟨⟨2619177 / 10000000, by norm_num [obstructionX_def]⟩,
        ⟨3949887 / 10000000, by norm_num [obstructionY_def]⟩⟩
    · exact ⟨⟨330333 / 1250000, by norm_num [obstructionX_def]⟩,
        ⟨3930573 / 10000000, by norm_num [obstructionY_def]⟩⟩
    · exact ⟨⟨33003 / 100000, by norm_num [obstructionX_def]⟩,
        ⟨833701 / 2500000, by norm_num [obstructionY_def]⟩⟩
    · exact ⟨⟨57 / 200, by norm_num [obstructionX_def]⟩,
        ⟨3932489 / 10000000, by norm_num [obstructionY_def]⟩⟩
  obtain ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩ := hQ i
  rcases hp with rfl | hswap
  · exact ⟨qx, qy, by rw [hqx, hqy]⟩
  · rw [Set.mem_singleton_iff.mp hswap]
    exact ⟨qy, qx, by rw [hqx, hqy]⟩

/-- For every subset `s : Set (ℝ × ℝ)`, the real measure `obstructionMeasure.real s` is rational. -/
theorem obstructionMeasure_real_rat (s : Set (ℝ × ℝ)) :
    ∃ w : ℚ, obstructionMeasure.real s = (w : ℝ) := by
  classical
  have hwQ : ∀ i : Fin 4, ∃ q : ℚ, obstructionWeight i / 2 = (q : ℝ) := fun i ↦ by
    fin_cases i
    · exact ⟨142569 / 1000000, by norm_num [obstructionWeight_def]⟩
    · exact ⟨1499169 / 20000000, by norm_num [obstructionWeight_def]⟩
    · exact ⟨2086751 / 20000000, by norm_num [obstructionWeight_def]⟩
    · exact ⟨35627 / 200000, by norm_num [obstructionWeight_def]⟩
  choose q hq using hwQ
  have hdirac : ∀ z : ℝ × ℝ, (Measure.dirac z) s = if z ∈ s then 1 else 0 := fun z ↦ by
    simp [Measure.dirac_apply, Set.indicator_apply]
  refine ⟨∑ i : Fin 4, q i *
      ((if (obstructionX i, obstructionY i) ∈ s then 1 else 0) +
        (if (obstructionY i, obstructionX i) ∈ s then 1 else 0)), ?_⟩
  rw [Measure.real, obstructionMeasure_def, sum_apply,
    ENNReal.toReal_sum fun i _ ↦ ?_]
  · rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hqi_nn : (0 : ℝ) ≤ (q i : ℝ) := hq i ▸ (half_pos (obstructionWeight_pos i)).le
    rw [smul_apply, add_apply, hdirac, hdirac, smul_eq_mul, ENNReal.toReal_mul, hq i,
      ENNReal.toReal_ofReal hqi_nn]
    by_cases h1 : (obstructionX i, obstructionY i) ∈ s <;>
      by_cases h2 : (obstructionY i, obstructionX i) ∈ s <;> simp [h1, h2]; norm_num
  · simp only [smul_apply, add_apply, hdirac, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩)

/-- Every point in `Measure.support obstructionMeasure` lies strictly inside `(0, 1)²` and
satisfies the strict inequality `max p.1 (1 - p.1) * max p.2 (1 - p.2) < muMinus⁻¹`. -/
theorem obstructionMeasure_support_strict :
    ∀ p ∈ Measure.support obstructionMeasure,
      p.1 ∈ Set.Ioo 0 1 ∧ p.2 ∈ Set.Ioo 0 1 ∧
        max p.1 (1 - p.1) * max p.2 (1 - p.2) < muMinus⁻¹ := by
  intro p hp
  rw [support_obstructionMeasure, Set.mem_iUnion] at hp
  rcases hp with ⟨i, hp⟩
  have hpair : ∀ k : Fin 4,
      obstructionX k ∈ Set.Ioo 0 1 ∧ obstructionY k ∈ Set.Ioo 0 1 ∧
        max (obstructionX k) (1 - obstructionX k) *
          max (obstructionY k) (1 - obstructionY k) < muMinus⁻¹ := fun k ↦ by
    rw [muMinus_def]
    fin_cases k <;> norm_num [obstructionX_def, obstructionY_def, Set.mem_Ioo]
  obtain ⟨hxk, hyk, hstrict⟩ := hpair i
  rcases hp with rfl | hswap
  · exact ⟨hxk, hyk, hstrict⟩
  · rw [Set.mem_singleton_iff.mp hswap]
    exact ⟨hyk, hxk, by rw [mul_comm]; exact hstrict⟩

/-- `Measure.support obstructionMeasure` is contained in the topological interior of
`marginalDomain muMinus`. -/
theorem support_obstructionMeasure_subset_interior_marginalDomain :
    Measure.support obstructionMeasure ⊆ interior (marginalDomain muMinus) := by
  set U : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Ioo 0 1 ∧ p.2 ∈ Set.Ioo 0 1 ∧
      max p.1 (1 - p.1) * max p.2 (1 - p.2) < muMinus⁻¹}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage continuous_snd
    have h3 : IsOpen {p : ℝ × ℝ | max p.1 (1 - p.1) * max p.2 (1 - p.2) < muMinus⁻¹} :=
      isOpen_lt
        ((continuous_fst.max (continuous_const.sub continuous_fst)).mul
          (continuous_snd.max (continuous_const.sub continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have hU_sub : U ⊆ marginalDomain muMinus := fun p ⟨hx, hy, hlt⟩ ↦
    mem_marginalDomain.mpr ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy, hlt.le⟩
  exact subset_trans (fun p hp ↦ obstructionMeasure_support_strict p hp)
    (interior_maximal hU_sub hU_open)

/-- `Measure.support obstructionMeasure` is contained in `marginalDomain muMinus`. -/
theorem support_obstructionMeasure_subset_marginalDomain :
    Measure.support obstructionMeasure ⊆ marginalDomain muMinus :=
  support_obstructionMeasure_subset_interior_marginalDomain.trans interior_subset

/-- `Measure.support obstructionMeasure` is contained in `[0, 1] × [0, 1]`. -/
theorem support_obstructionMeasure_subset_Icc :
    Measure.support obstructionMeasure ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := fun p hp ↦ by
  obtain ⟨hx, hy, _⟩ := mem_marginalDomain.mp (support_obstructionMeasure_subset_marginalDomain hp)
  exact ⟨hx, hy⟩

/-- Integration of any symmetric function `f(x, y) = f(y, x)` against `obstructionMeasure` reduces
to the four-term sum `∑ i : Fin 4, obstructionWeight i * f (obstructionX i, obstructionY i)`. -/
theorem integral_obstructionMeasure_of_symm {f : ℝ × ℝ → ℝ}
    (hsymm : ∀ x y : ℝ, f (y, x) = f (x, y)) :
    ∫ p, f p ∂obstructionMeasure =
      ∑ i : Fin 4, obstructionWeight i * f (obstructionX i, obstructionY i) := by
  have hint_dirac : ∀ z : ℝ × ℝ, Integrable f (Measure.dirac z) :=
    fun z ↦ integrable_dirac (by simp)
  rw [obstructionMeasure_def, integral_finsetSum_measure fun i _ ↦
    ((hint_dirac _).add_measure (hint_dirac _)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw_nonneg : 0 ≤ obstructionWeight i / 2 := (half_pos (obstructionWeight_pos i)).le
  rw [integral_smul_measure, integral_add_measure (hint_dirac _) (hint_dirac _),
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw_nonneg, smul_eq_mul, hsymm]
  ring

end ObstructionMeasure

/-! ### 4. Certified Obstruction Inequalities and Impossibility of Convex Combinations -/

section ObstructionVerification

private def obsScale : ℤ := 10000000
private def obsScaleSq : ℤ := 100000000000000
private def obsScaleNat : ℕ := 10000000
private def obsScaleSqNat : ℕ := 100000000000000

private def obsXNat : Fin 4 → ℕ := ![2619177, 2642664, 3300300, 2850000]
private def obsYNat : Fin 4 → ℕ := ![3949887, 3930573, 3334804, 3932489]
private def obsXInt : Fin 4 → ℤ := ![2619177, 2642664, 3300300, 2850000]
private def obsYInt : Fin 4 → ℤ := ![3949887, 3930573, 3334804, 3932489]
private def obsWInt : Fin 4 → ℤ := ![2851380, 1499169, 2086751, 3562700]

private def obsParamInt : Fin 10 → ℤ :=
  ![0, 2619177, 2642664, 2850000, 3300300, 3334804, 3930573, 3932489, 3949887, 10000000]

private def obsParam (a : Fin 10) : ℝ := (obsParamInt a : ℝ) / (obsScale : ℝ)

private lemma obsScale_posR : (0 : ℝ) < (obsScale : ℝ) := by norm_num [obsScale]

private lemma obstructionX_eq_int (i : Fin 4) :
    obstructionX i = (obsXInt i : ℝ) / (obsScale : ℝ) := by
  fin_cases i <;> norm_num [obstructionX_def, obsXInt, obsScale]

private lemma obstructionY_eq_int (i : Fin 4) :
    obstructionY i = (obsYInt i : ℝ) / (obsScale : ℝ) := by
  fin_cases i <;> norm_num [obstructionY_def, obsYInt, obsScale]

private lemma obstructionWeight_eq_int (i : Fin 4) :
    obstructionWeight i = (obsWInt i : ℝ) / (obsScale : ℝ) := by
  fin_cases i <;> norm_num [obstructionWeight_def, obsWInt, obsScale]

private lemma strictMono_obsParam : StrictMono obsParam := by
  have hint : ∀ a b : Fin 10, a < b → obsParamInt a < obsParamInt b := by decide
  intro a b hab
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr (hint a b hab)) obsScale_posR

private lemma paramSupport_obstructionMeasure_subset_range :
    paramSupport obstructionMeasure ⊆ Set.range obsParam := by
  have hx_mem : ∀ i : Fin 4, obstructionX i ∈ Set.range obsParam := fun i ↦ by
    fin_cases i
    · exact ⟨1, by norm_num [obsParam, obsParamInt, obsScale, obstructionX_def]⟩
    · exact ⟨2, by norm_num [obsParam, obsParamInt, obsScale, obstructionX_def]⟩
    · exact ⟨4, by norm_num [obsParam, obsParamInt, obsScale, obstructionX_def]⟩
    · exact ⟨3, by norm_num [obsParam, obsParamInt, obsScale, obstructionX_def]⟩
  have hy_mem : ∀ i : Fin 4, obstructionY i ∈ Set.range obsParam := fun i ↦ by
    fin_cases i
    · exact ⟨8, by norm_num [obsParam, obsParamInt, obsScale, obstructionY_def]⟩
    · exact ⟨6, by norm_num [obsParam, obsParamInt, obsScale, obstructionY_def]⟩
    · exact ⟨5, by norm_num [obsParam, obsParamInt, obsScale, obstructionY_def]⟩
    · exact ⟨7, by norm_num [obsParam, obsParamInt, obsScale, obstructionY_def]⟩
  intro z hz
  rcases mem_paramSupport.mp hz with (rfl | rfl) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨0, by norm_num [obsParam, obsParamInt, obsScale]⟩
  · exact ⟨9, by norm_num [obsParam, obsParamInt, obsScale]⟩
  · rw [support_obstructionMeasure, Set.mem_iUnion] at hp
    rcases hp with ⟨i, rfl | hswap⟩
    · exact hx_mem i
    · rw [Set.mem_singleton_iff.mp hswap]; exact hy_mem i
  · rw [support_obstructionMeasure, Set.mem_iUnion] at hp
    rcases hp with ⟨i, rfl | hswap⟩
    · exact hy_mem i
    · rw [Set.mem_singleton_iff.mp hswap]; exact hx_mem i

private def buildObsEntTuple (i : Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  let x := obsXNat i
  let y := obsYNat i
  (certBinEntLower x obsScaleNat,
   certBinEntLower y obsScaleNat,
   certBinEntLower (x * (obsScaleNat - y)) obsScaleSqNat,
   certBinEntLower (y * (obsScaleNat - x)) obsScaleSqNat)

private def obsEntCache :
    (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) :=
  (buildObsEntTuple 0, buildObsEntTuple 1, buildObsEntTuple 2, buildObsEntTuple 3)

private def getObsEntTuple
    (c : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
    (i : Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  match i with
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2.1
  | ⟨2, _⟩ => c.2.2.1
  | ⟨_, _⟩ => c.2.2.2

private lemma getObsEntTuple_cache (i : Fin 4) :
    getObsEntTuple obsEntCache i = buildObsEntTuple i := by
  fin_cases i <;> rfl

private lemma obsEntTuple_bounds (i : Fin 4) :
    let e := getObsEntTuple obsEntCache i
    (e.1 : ℝ) / (logScale : ℝ) ≤ binEntropyTwo (obstructionX i) ∧
      (e.2.1 : ℝ) / (logScale : ℝ) ≤ binEntropyTwo (obstructionY i) ∧
      (e.2.2.1 : ℝ) / (logScale : ℝ) ≤ binEntropyTwo (obstructionX i * (1 - obstructionY i)) ∧
      (e.2.2.2 : ℝ) / (logScale : ℝ) ≤ binEntropyTwo (obstructionY i * (1 - obstructionX i)) := by
  rw [getObsEntTuple_cache]
  dsimp only [buildObsEntTuple]
  have hx_lt : obsXNat i < obsScaleNat := by fin_cases i <;> decide
  have hx_pos : 0 < obsXNat i := by fin_cases i <;> decide
  have hy_lt : obsYNat i < obsScaleNat := by fin_cases i <;> decide
  have hy_pos : 0 < obsYNat i := by fin_cases i <;> decide
  have hp_pos : 0 < obsXNat i * (obsScaleNat - obsYNat i) := by fin_cases i <;> decide
  have hp_lt : obsXNat i * (obsScaleNat - obsYNat i) < obsScaleSqNat := by fin_cases i <;> decide
  have hq_pos : 0 < obsYNat i * (obsScaleNat - obsXNat i) := by fin_cases i <;> decide
  have hq_lt : obsYNat i * (obsScaleNat - obsXNat i) < obsScaleSqNat := by fin_cases i <;> decide
  have hxeq : ((obsXNat i : ℝ) / (obsScaleNat : ℝ)) = obstructionX i := by
    fin_cases i <;> norm_num [obsXNat, obsScaleNat, obstructionX_def]
  have hyeq : ((obsYNat i : ℝ) / (obsScaleNat : ℝ)) = obstructionY i := by
    fin_cases i <;> norm_num [obsYNat, obsScaleNat, obstructionY_def]
  have hpeq : (((obsXNat i * (obsScaleNat - obsYNat i) : ℕ) : ℝ) / (obsScaleSqNat : ℝ)) =
      obstructionX i * (1 - obstructionY i) := by
    fin_cases i <;> norm_num [obsXNat, obsYNat, obsScaleNat, obsScaleSqNat,
      obstructionX_def, obstructionY_def]
  have hqeq : (((obsYNat i * (obsScaleNat - obsXNat i) : ℕ) : ℝ) / (obsScaleSqNat : ℝ)) =
      obstructionY i * (1 - obstructionX i) := by
    fin_cases i <;> norm_num [obsXNat, obsYNat, obsScaleNat, obsScaleSqNat,
      obstructionX_def, obstructionY_def]
  exact ⟨hxeq ▸ certBinEntLower_le hx_pos hx_lt,
    hyeq ▸ certBinEntLower_le hy_pos hy_lt,
    hpeq ▸ certBinEntLower_le hp_pos hp_lt,
    hqeq ▸ certBinEntLower_le hq_pos hq_lt⟩

private lemma logb_muMinus_add_margin_le :
    Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) ≤
      ((certLog2Upper 11197 5000 + 10000 : ℤ) : ℝ) / (logScale : ℝ) := by
  have hmu : Real.logb 2 muMinus ≤ (certLog2Upper 11197 5000 : ℝ) / (logScale : ℝ) := by
    rw [muMinus_def]
    simpa using le_certLog2Upper (p := 11197) (q := 5000) (by norm_num) (by norm_num)
  have hls : (logScale : ℝ) = 10 ^ 9 := by
    change ((10 ^ 9 : ℕ) : ℝ) = 10 ^ 9
    norm_num
  have hten : (10 : ℝ) ^ (-5 : ℤ) = (10000 : ℝ) / (logScale : ℝ) := by
    rw [hls]; norm_num
  rw [hten, Int.cast_add, add_div]
  have h10k : ((10000 : ℤ) : ℝ) = (10000 : ℝ) := by norm_num
  linarith [hmu, h10k]

private def qTermInt
    (c : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
    (fhLo : ℤ) (i : Fin 4) : ℤ :=
  let x := obsXInt i
  let y := obsYInt i
  let e := getObsEntTuple c i
  obsWInt i *
    (x * (obsScale - y) * e.1 + y * (obsScale - x) * e.2.1 +
      obsScaleSq * e.2.2.1 + obsScaleSq * e.2.2.2 +
      obsScale * (2 * obsScale - x - y) * fhLo)

private def checkObstructionQ : Bool :=
  let c := obsEntCache
  let fhLo := certLog2Lower 9 4
  let target := certLog2Upper 11197 5000 + 10000
  decide (3 * obsScale * obsScaleSq * target <
    qTermInt c fhLo 0 + qTermInt c fhLo 1 + qTermInt c fhLo 2 + qTermInt c fhLo 3)

private lemma checkObstructionQ_true : checkObstructionQ = true := by decide

/-- Strict `10⁻⁵`-margin integral inequality
`Real.logb 2 muMinus + 10⁻⁵ < ∫ p, qBound p.1 p.2 ∂obstructionMeasure`. -/
theorem integral_qBound_obstructionMeasure_gt :
    Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) < ∫ p, qBound p.1 p.2 ∂obstructionMeasure := by
  rw [integral_obstructionMeasure_of_symm fun x y ↦ qBound_symm y x]
  have hchk : 3 * obsScale * obsScaleSq * (certLog2Upper 11197 5000 + 10000) <
      ∑ i : Fin 4, qTermInt obsEntCache (certLog2Lower 9 4) i := by
    rw [Fin.sum_univ_four]
    simpa [add_assoc] using decide_eq_true_eq.mp checkObstructionQ_true
  have hfh : (certLog2Lower 9 4 : ℝ) / (logScale : ℝ) ≤ fhLog := by
    rw [fhLog_def]
    simpa using certLog2Lower_le (p := 9) (q := 4) (by norm_num) (by norm_num)
  have hlsR : (0 : ℝ) < (logScale : ℝ) := Nat.cast_pos.mpr logScale_pos
  have hdenR : (0 : ℝ) < 3 * (obsScale : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ) := by
    have : (0 : ℝ) < obsScale := by norm_num [obsScale]
    have : (0 : ℝ) < obsScaleSq := by norm_num [obsScaleSq]
    positivity
  have hterm_le : ∀ i : Fin 4,
      (qTermInt obsEntCache (certLog2Lower 9 4) i : ℝ) /
          (3 * (obsScale : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) ≤
        obstructionWeight i * qBound (obstructionX i) (obstructionY i) := fun i ↦ by
    obtain ⟨hb1, hb2, hb3, hb4⟩ := obsEntTuple_bounds i
    have hxI : obstructionX i ∈ Set.Icc 0 1 := by fin_cases i <;> norm_num [obstructionX_def]
    have hyI : obstructionY i ∈ Set.Icc 0 1 := by fin_cases i <;> norm_num [obstructionY_def]
    have hw0 : 0 ≤ obstructionWeight i := (obstructionWeight_pos i).le
    have hpx : 0 ≤ obstructionX i * (1 - obstructionY i) :=
      mul_nonneg hxI.1 (sub_nonneg.mpr hyI.2)
    have hpy : 0 ≤ obstructionY i * (1 - obstructionX i) :=
      mul_nonneg hyI.1 (sub_nonneg.mpr hxI.2)
    have h2xy : 0 ≤ 2 - obstructionX i - obstructionY i := by linarith [hxI.2, hyI.2]
    set e := getObsEntTuple obsEntCache i
    have hq_lo : ((obstructionX i * (1 - obstructionY i)) * ((e.1 : ℝ) / logScale) +
          (obstructionY i * (1 - obstructionX i)) * ((e.2.1 : ℝ) / logScale) +
          (e.2.2.1 : ℝ) / logScale + (e.2.2.2 : ℝ) / logScale +
          (2 - obstructionX i - obstructionY i) * ((certLog2Lower 9 4 : ℝ) / logScale)) / 3 ≤
        qBound (obstructionX i) (obstructionY i) := by
      rw [qBound_def, fDirect_def]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hb1 hpx, mul_le_mul_of_nonneg_left hb2 hpy, hb3, hb4,
        mul_le_mul_of_nonneg_left hfh h2xy]
    have heq : (qTermInt obsEntCache (certLog2Lower 9 4) i : ℝ) /
          (3 * (obsScale : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) =
        obstructionWeight i *
          (((obstructionX i * (1 - obstructionY i)) * ((e.1 : ℝ) / logScale) +
            (obstructionY i * (1 - obstructionX i)) * ((e.2.1 : ℝ) / logScale) +
            (e.2.2.1 : ℝ) / logScale + (e.2.2.2 : ℝ) / logScale +
            (2 - obstructionX i - obstructionY i) *
              ((certLog2Lower 9 4 : ℝ) / logScale)) / 3) := by
      rw [obstructionX_eq_int, obstructionY_eq_int, obstructionWeight_eq_int]
      dsimp only [qTermInt, e]
      have hs1 : (obsScale : ℝ) ≠ 0 := by norm_num [obsScale]
      have hs2 : (obsScaleSq : ℝ) = (obsScale : ℝ) * (obsScale : ℝ) := by
        norm_num [obsScale, obsScaleSq]
      push_cast; rw [hs2]; field_simp [hs1, hlsR.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hq_lo hw0
  have hstrictR : ((certLog2Upper 11197 5000 + 10000 : ℤ) : ℝ) / (logScale : ℝ) <
      (∑ i : Fin 4, (qTermInt obsEntCache (certLog2Lower 9 4) i : ℝ)) /
        (3 * (obsScale : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) := by
    rw [div_lt_div_iff₀ hlsR hdenR]
    have hcast : (3 * (obsScale : ℝ) * (obsScaleSq : ℝ)) *
          ((certLog2Upper 11197 5000 + 10000 : ℤ) : ℝ) <
        ∑ i : Fin 4, (qTermInt obsEntCache (certLog2Lower 9 4) i : ℝ) := by
      exact_mod_cast hchk
    nlinarith
  refine logb_muMinus_add_margin_le.trans_lt (hstrictR.trans_le ?_)
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦ hterm_le i

private def wCxInt (L T X Y : ℤ) : ℤ :=
  obsScale * max (L - Y) 0 + max (X - L) 0 * (obsScale - Y) +
    (obsScale - Y) * max (T - max L Y) 0

private def wCpInt (L T X : ℤ) : ℤ :=
  obsScale * (obsScale - max (X - L) 0 + (T - L))

private def wTermInt
    (c : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
    (L T : ℤ) (i : Fin 4) : ℤ :=
  let X := obsXInt i
  let Y := obsYInt i
  let e := getObsEntTuple c i
  obsWInt i *
    (wCxInt L T X Y * e.1 + wCxInt L T Y X * e.2.1 +
      wCpInt L T X * e.2.2.1 + wCpInt L T Y * e.2.2.2)

private def wPairSumInt
    (c : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ))
    (L T : ℤ) : ℤ :=
  wTermInt c L T 0 + wTermInt c L T 1 + wTermInt c L T 2 + wTermInt c L T 3

private def checkObstructionW : Bool :=
  let c := obsEntCache
  let target := certLog2Upper 11197 5000 + 10000
  decide (∀ a : Fin 10, ∀ b : Fin 10, a ≤ b →
    (obsScale + 2 * obsParamInt b - obsParamInt a) * obsScaleSq * target <
      wPairSumInt c (obsParamInt a) (obsParamInt b))

private lemma checkObstructionW_true : checkObstructionW = true := by decide

private lemma posPart_div_obsScale (A B : ℤ) :
    ((A : ℝ) / (obsScale : ℝ) - (B : ℝ) / (obsScale : ℝ))⁺ =
      ((max (A - B) 0 : ℤ) : ℝ) / (obsScale : ℝ) := by
  have hD := obsScale_posR
  rw [← sub_div, ← Int.cast_sub, posPart_def]
  rcases le_total 0 (A - B) with h | h
  · have hR : (0 : ℝ) ≤ ((A - B : ℤ) : ℝ) := by exact_mod_cast h
    rw [max_eq_left h, max_eq_left (div_nonneg hR hD.le)]
  · have hR : ((A - B : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg hR hD.le),
      Int.cast_zero, zero_div]

private lemma max_div_obsScale (A B : ℤ) :
    max ((A : ℝ) / (obsScale : ℝ)) ((B : ℝ) / (obsScale : ℝ)) =
      ((max A B : ℤ) : ℝ) / (obsScale : ℝ) := by
  have hD := obsScale_posR
  rcases le_total A B with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (Int.cast_le.mpr h) hD.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (Int.cast_le.mpr h) hD.le)]

private lemma wCxInt_eq (L T X Y : ℤ) :
    (wCxInt L T X Y : ℝ) / (obsScaleSq : ℝ) =
      ((L : ℝ) / obsScale - (Y : ℝ) / obsScale)⁺ +
        ((X : ℝ) / obsScale - (L : ℝ) / obsScale)⁺ * (1 - (Y : ℝ) / obsScale) +
        (1 - (Y : ℝ) / obsScale) *
          ((T : ℝ) / obsScale - max ((L : ℝ) / obsScale) ((Y : ℝ) / obsScale))⁺ := by
  rw [max_div_obsScale, posPart_div_obsScale, posPart_div_obsScale, posPart_div_obsScale]
  dsimp only [wCxInt]
  have hs1 : (obsScale : ℝ) ≠ 0 := obsScale_posR.ne'
  have hs2 : (obsScaleSq : ℝ) = (obsScale : ℝ) * (obsScale : ℝ) := by
    norm_num [obsScale, obsScaleSq]
  push_cast; rw [hs2]; field_simp [hs1]

private lemma wCpInt_eq (L T X : ℤ) :
    (wCpInt L T X : ℝ) / (obsScaleSq : ℝ) =
      1 - ((X : ℝ) / obsScale - (L : ℝ) / obsScale)⁺ +
        ((T : ℝ) / obsScale - (L : ℝ) / obsScale) := by
  rw [posPart_div_obsScale]
  dsimp only [wCpInt]
  have hs1 : (obsScale : ℝ) ≠ 0 := obsScale_posR.ne'
  have hs2 : (obsScaleSq : ℝ) = (obsScale : ℝ) * (obsScale : ℝ) := by
    norm_num [obsScale, obsScaleSq]
  push_cast; rw [hs2]; field_simp [hs1]

private lemma integral_wBound_obsParam_gt {a b : Fin 10} (hab : a ≤ b) :
    Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) <
      ∫ p, wBound (obsParam a) (obsParam b) p.1 p.2 ∂obstructionMeasure := by
  rw [integral_obstructionMeasure_of_symm fun x y ↦ wBound_symm _ _ y x]
  set L := obsParamInt a
  set T := obsParamInt b
  have hL0 : 0 ≤ L := by fin_cases a <;> decide
  have hmono : ∀ u v : Fin 10, u ≤ v → obsParamInt u ≤ obsParamInt v := by decide
  have hLT : L ≤ T := hmono a b hab
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL0
  have hlam0 : 0 ≤ obsParam a := div_nonneg hLR obsScale_posR.le
  have hdInt_pos : 0 < obsScale + 2 * T - L := by
    have : 0 < obsScale := by decide
    omega
  have hdR_pos : (0 : ℝ) < ((obsScale + 2 * T - L : ℤ) : ℝ) := Int.cast_pos.mpr hdInt_pos
  have hd_eq : 1 + 2 * obsParam b - obsParam a =
      ((obsScale + 2 * T - L : ℤ) : ℝ) / (obsScale : ℝ) := by
    dsimp only [obsParam, L, T]; push_cast; field_simp [obsScale_posR.ne']
  have hlsR : (0 : ℝ) < (logScale : ℝ) := Nat.cast_pos.mpr logScale_pos
  have hsq_pos : (0 : ℝ) < (obsScaleSq : ℝ) := by norm_num [obsScaleSq]
  have hdenR : (0 : ℝ) <
      ((obsScale + 2 * T - L : ℤ) : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ) :=
    mul_pos (mul_pos hdR_pos hsq_pos) hlsR
  have hchk : (obsScale + 2 * T - L) * obsScaleSq * (certLog2Upper 11197 5000 + 10000) <
      ∑ i : Fin 4, wTermInt obsEntCache L T i := by
    rw [Fin.sum_univ_four]
    simpa [wPairSumInt, add_assoc] using (decide_eq_true_eq.mp checkObstructionW_true) a b hab
  have hterm_le : ∀ i : Fin 4,
      (wTermInt obsEntCache L T i : ℝ) /
        (((obsScale + 2 * T - L : ℤ) : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) ≤
        obstructionWeight i *
          wBound (obsParam a) (obsParam b) (obstructionX i) (obstructionY i) := fun i ↦ by
    obtain ⟨hb1, hb2, hb3, hb4⟩ := obsEntTuple_bounds i
    set X := obsXInt i
    set Y := obsYInt i
    set e := getObsEntTuple obsEntCache i
    have hXY : X ≤ obsScale ∧ Y ≤ obsScale := by fin_cases i <;> decide
    have hcx_nn : 0 ≤ (wCxInt L T X Y : ℝ) / (obsScaleSq : ℝ) := by
      have h1 : 0 ≤ obsScale - Y := by omega
      have h2 : 0 ≤ obsScale := by decide
      have hz : 0 ≤ wCxInt L T X Y := by dsimp only [wCxInt]; positivity
      exact div_nonneg (by exact_mod_cast hz) hsq_pos.le
    have hcy_nn : 0 ≤ (wCxInt L T Y X : ℝ) / (obsScaleSq : ℝ) := by
      have h1 : 0 ≤ obsScale - X := by omega
      have h2 : 0 ≤ obsScale := by decide
      have hz : 0 ≤ wCxInt L T Y X := by dsimp only [wCxInt]; positivity
      exact div_nonneg (by exact_mod_cast hz) hsq_pos.le
    have hcp_nn : 0 ≤ (wCpInt L T X : ℝ) / (obsScaleSq : ℝ) := by
      have hmax_le : max (X - L) 0 ≤ obsScale := max_le (by omega) (by decide)
      have hz : 0 ≤ wCpInt L T X := by dsimp only [wCpInt]; exact mul_nonneg (by decide) (by omega)
      exact div_nonneg (by exact_mod_cast hz) hsq_pos.le
    have hcq_nn : 0 ≤ (wCpInt L T Y : ℝ) / (obsScaleSq : ℝ) := by
      have hmax_le : max (Y - L) 0 ≤ obsScale := max_le (by omega) (by decide)
      have hz : 0 ≤ wCpInt L T Y := by dsimp only [wCpInt]; exact mul_nonneg (by decide) (by omega)
      exact div_nonneg (by exact_mod_cast hz) hsq_pos.le
    have hc1 : (obsParam a - obstructionY i)⁺ +
          (obstructionX i - obsParam a)⁺ * (1 - obstructionY i) +
          (1 - obstructionY i) * (obsParam b - max (obsParam a) (obstructionY i))⁺ =
        (wCxInt L T X Y : ℝ) / (obsScaleSq : ℝ) := by
      rw [obstructionX_eq_int, obstructionY_eq_int]
      exact (wCxInt_eq L T X Y).symm
    have hc2 : (obsParam a - obstructionX i)⁺ +
          (obstructionY i - obsParam a)⁺ * (1 - obstructionX i) +
          (1 - obstructionX i) * (obsParam b - max (obsParam a) (obstructionX i))⁺ =
        (wCxInt L T Y X : ℝ) / (obsScaleSq : ℝ) := by
      rw [obstructionX_eq_int, obstructionY_eq_int]
      exact (wCxInt_eq L T Y X).symm
    have hc3 : 1 - (obstructionX i - obsParam a)⁺ + (obsParam b - obsParam a) =
        (wCpInt L T X : ℝ) / (obsScaleSq : ℝ) := by
      rw [obstructionX_eq_int]
      exact (wCpInt_eq L T X).symm
    have hc4 : 1 - (obstructionY i - obsParam a)⁺ + (obsParam b - obsParam a) =
        (wCpInt L T Y : ℝ) / (obsScaleSq : ℝ) := by
      rw [obstructionY_eq_int]
      exact (wCpInt_eq L T Y).symm
    have hd_pos : 0 < 1 + 2 * obsParam b - obsParam a := by
      rw [hd_eq]; exact div_pos hdR_pos obsScale_posR
    have hnum_le : ((wCxInt L T X Y : ℝ) / obsScaleSq) * ((e.1 : ℝ) / logScale) +
          ((wCxInt L T Y X : ℝ) / obsScaleSq) * ((e.2.1 : ℝ) / logScale) +
          ((wCpInt L T X : ℝ) / obsScaleSq) * ((e.2.2.1 : ℝ) / logScale) +
          ((wCpInt L T Y : ℝ) / obsScaleSq) * ((e.2.2.2 : ℝ) / logScale) ≤
        (1 + 2 * obsParam b - obsParam a) *
          wBound (obsParam a) (obsParam b) (obstructionX i) (obstructionY i) := by
      rw [wBound_eq_binEntropyTwo_linear hlam0, mul_div_cancel₀ _ hd_pos.ne', hc1, hc2, hc3, hc4]
      linarith [mul_le_mul_of_nonneg_left hb1 hcx_nn, mul_le_mul_of_nonneg_left hb2 hcy_nn,
        mul_le_mul_of_nonneg_left hb3 hcp_nn, mul_le_mul_of_nonneg_left hb4 hcq_nn]
    have hdiv_le : (((wCxInt L T X Y : ℝ) / obsScaleSq) * ((e.1 : ℝ) / logScale) +
          ((wCxInt L T Y X : ℝ) / obsScaleSq) * ((e.2.1 : ℝ) / logScale) +
          ((wCpInt L T X : ℝ) / obsScaleSq) * ((e.2.2.1 : ℝ) / logScale) +
          ((wCpInt L T Y : ℝ) / obsScaleSq) * ((e.2.2.2 : ℝ) / logScale)) /
          (1 + 2 * obsParam b - obsParam a) ≤
        wBound (obsParam a) (obsParam b) (obstructionX i) (obstructionY i) :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    have hid : (wTermInt obsEntCache L T i : ℝ) /
        (((obsScale + 2 * T - L : ℤ) : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) =
        obstructionWeight i *
          ((((wCxInt L T X Y : ℝ) / obsScaleSq) * ((e.1 : ℝ) / logScale) +
            ((wCxInt L T Y X : ℝ) / obsScaleSq) * ((e.2.1 : ℝ) / logScale) +
            ((wCpInt L T X : ℝ) / obsScaleSq) * ((e.2.2.1 : ℝ) / logScale) +
            ((wCpInt L T Y : ℝ) / obsScaleSq) * ((e.2.2.2 : ℝ) / logScale)) /
            (1 + 2 * obsParam b - obsParam a)) := by
      rw [obstructionWeight_eq_int, hd_eq]
      dsimp only [wTermInt, X, Y, e]
      push_cast; field_simp [obsScale_posR.ne', hsq_pos.ne', hlsR.ne', hdR_pos.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_left hdiv_le (obstructionWeight_pos i).le
  have hstrictR : ((certLog2Upper 11197 5000 + 10000 : ℤ) : ℝ) / (logScale : ℝ) <
      (∑ i : Fin 4, (wTermInt obsEntCache L T i : ℝ)) /
        (((obsScale + 2 * T - L : ℤ) : ℝ) * (obsScaleSq : ℝ) * (logScale : ℝ)) := by
    rw [div_lt_div_iff₀ hlsR hdenR]
    have hcast : (((obsScale + 2 * T - L : ℤ) : ℝ) * (obsScaleSq : ℝ)) *
          ((certLog2Upper 11197 5000 + 10000 : ℤ) : ℝ) <
        ∑ i : Fin 4, (wTermInt obsEntCache L T i : ℝ) := by
      exact_mod_cast hchk
    nlinarith
  refine logb_muMinus_add_margin_le.trans_lt (hstrictR.trans_le ?_)
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦ hterm_le i

/-- Strict `10⁻⁵`-margin integral inequality
`Real.logb 2 muMinus + 10⁻⁵ < ∫ p, wBound lam tau p.1 p.2 ∂obstructionMeasure` for all parameters
`0 ≤ lam ≤ tau ≤ 1`. -/
theorem integral_wBound_obstructionMeasure_gt {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau)
    (htau1 : tau ≤ 1) :
    Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) <
      ∫ p, wBound lam tau p.1 p.2 ∂obstructionMeasure := by
  refine forall_integral_wBound_gt_of_paramSupport obstructionMeasure
    finite_support_obstructionMeasure support_obstructionMeasure_subset_Icc ?_ hlam htau htau1
  intro lam₀ hlam₀ tau₀ htau₀ hle₀
  obtain ⟨a, rfl⟩ := paramSupport_obstructionMeasure_subset_range hlam₀
  obtain ⟨b, rfl⟩ := paramSupport_obstructionMeasure_subset_range htau₀
  exact integral_wBound_obsParam_gt (strictMono_obsParam.le_iff_le.mp hle₀)

/-- Existence of a symmetric finitely supported rational Borel probability measure `ν` supported
strictly inside the interior of `marginalDomain muMinus` such that both `∫ Q dν` and all
`∫ W_{λ, τ} dν` (`0 ≤ λ ≤ τ ≤ 1`) strictly exceed `Real.logb 2 muMinus + 10⁻⁵`. -/
theorem exists_obstruction_measure :
    ∃ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure ν ∧
      ν.map Prod.swap = ν ∧
      (Measure.support ν).Finite ∧
      (∀ p ∈ Measure.support ν, ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))) ∧
      (∀ s : Set (ℝ × ℝ), ∃ w : ℚ, ν.real s = (w : ℝ)) ∧
      Measure.support ν ⊆ interior (marginalDomain muMinus) ∧
      Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) < ∫ p, qBound p.1 p.2 ∂ν ∧
      ∀ lam tau : ℝ, 0 ≤ lam → lam ≤ tau → tau ≤ 1 →
        Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) < ∫ p, wBound lam tau p.1 p.2 ∂ν :=
  ⟨obstructionMeasure, inferInstance, obstructionMeasure_map_swap,
    finite_support_obstructionMeasure, obstructionMeasure_support_rat, obstructionMeasure_real_rat,
    support_obstructionMeasure_subset_interior_marginalDomain,
    integral_qBound_obstructionMeasure_gt, fun _ _ ↦ integral_wBound_obstructionMeasure_gt⟩

/-- Integrating any finite convex combination of `qBound` and `wBound (lam j) (tau j)`
(`0 ≤ lam j ≤ tau j ≤ 1`) against `obstructionMeasure` yields a value strictly greater than
`Real.logb 2 muMinus + 10⁻⁵`. -/
theorem integral_convex_comb_obstructionMeasure_gt {r : ℕ} {α₀ : ℝ} {α lam tau : Fin r → ℝ}
    (hα₀ : 0 ≤ α₀) (hα : ∀ j, 0 ≤ α j) (hsum : α₀ + ∑ j : Fin r, α j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1) :
    Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) <
      ∫ p, (α₀ * qBound p.1 p.2 + ∑ j : Fin r, α j * wBound (lam j) (tau j) p.1 p.2)
        ∂obstructionMeasure := by
  have hint_q : Integrable (fun p : ℝ × ℝ ↦ α₀ * qBound p.1 p.2) obstructionMeasure :=
    integrable_of_finite_support finite_support_obstructionMeasure _
  have hint_w : ∀ j : Fin r,
      Integrable (fun p : ℝ × ℝ ↦ α j * wBound (lam j) (tau j) p.1 p.2) obstructionMeasure :=
    fun j ↦ integrable_of_finite_support finite_support_obstructionMeasure _
  rw [integral_add hint_q (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_w j]
  simp_rw [integral_const_mul]
  set c : ℝ := Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ)
  have hq_gt : c < ∫ p, qBound p.1 p.2 ∂obstructionMeasure := integral_qBound_obstructionMeasure_gt
  have hw_gt : ∀ j : Fin r, c < ∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure :=
    fun j ↦ integral_wBound_obstructionMeasure_gt (hlam j) (htau j) (htau1 j)
  have hsum_sub : ∑ j : Fin r,
        α j * ((∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) - c) =
      (∑ j : Fin r, α j * ∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) -
        (∑ j : Fin r, α j) * c := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum_c : α₀ * c + (∑ j : Fin r, α j) * c = c := by
    rw [← add_mul, hsum, one_mul]
  have hdiff : (α₀ * ∫ p, qBound p.1 p.2 ∂obstructionMeasure) +
        (∑ j : Fin r, α j * ∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) - c =
      α₀ * ((∫ p, qBound p.1 p.2 ∂obstructionMeasure) - c) +
        ∑ j : Fin r, α j * ((∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) - c) := by
    linarith [hsum_c, hsum_sub, mul_sub α₀ (∫ p, qBound p.1 p.2 ∂obstructionMeasure) c]
  rcases eq_or_lt_of_le hα₀ with rfl | hα₀_pos
  · have hex_pos : ∃ j : Fin r, 0 < α j := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ j : Fin r, α j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_pos
    have hsum_pos : 0 < ∑ j : Fin r,
        α j * ((∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) - c) :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hα j) (sub_pos.mpr (hw_gt j)).le)
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (sub_pos.mpr (hw_gt j₀))⟩
    linarith
  · have hsum_nn : 0 ≤ ∑ j : Fin r,
        α j * ((∫ p, wBound (lam j) (tau j) p.1 p.2 ∂obstructionMeasure) - c) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (sub_pos.mpr (hw_gt j)).le
    have h0_pos : 0 < α₀ * ((∫ p, qBound p.1 p.2 ∂obstructionMeasure) - c) :=
      mul_pos hα₀_pos (sub_pos.mpr hq_gt)
    linarith

/-- For every finite convex combination of `qBound` and `wBound (lam j) (tau j)`
(`0 ≤ lam j ≤ tau j ≤ 1`), there exists a point `(x, y)` in the interior of
`marginalDomain muMinus` at which the convex combination strictly exceeds
`Real.logb 2 muMinus + 10⁻⁵`. -/
theorem exists_mem_interior_marginalDomain_convex_comb_gt {r : ℕ} {α₀ : ℝ} {α lam tau : Fin r → ℝ}
    (hα₀ : 0 ≤ α₀) (hα : ∀ j, 0 ≤ α j) (hsum : α₀ + ∑ j : Fin r, α j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1) :
    ∃ p ∈ interior (marginalDomain muMinus),
      Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) <
        α₀ * qBound p.1 p.2 + ∑ j : Fin r, α j * wBound (lam j) (tau j) p.1 p.2 := by
  by_contra h
  push Not at h
  have hint_le := integral_le_of_forall_mem_support finite_support_obstructionMeasure fun p hp ↦
    h p (support_obstructionMeasure_subset_interior_marginalDomain hp)
  have hint_gt := integral_convex_comb_obstructionMeasure_gt hα₀ hα hsum hlam htau htau1
  linarith

/-- No finite convex combination of `qBound` and the two-parameter potentials `wBound lam tau`
(`0 ≤ lam ≤ tau ≤ 1`) can be bounded above by `Real.logb 2 muMinus` everywhere on
`marginalDomain muMinus`. -/
theorem not_forall_convex_comb_le_logb_muMinus {r : ℕ} {α₀ : ℝ} {α lam tau : Fin r → ℝ}
    (hα₀ : 0 ≤ α₀) (hα : ∀ j, 0 ≤ α j) (hsum : α₀ + ∑ j : Fin r, α j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1) :
    ¬ ∀ p ∈ marginalDomain muMinus,
      α₀ * qBound p.1 p.2 + ∑ j : Fin r, α j * wBound (lam j) (tau j) p.1 p.2 ≤
        Real.logb 2 muMinus := by
  intro hle
  obtain ⟨p, hp_int, hgt⟩ :=
    exists_mem_interior_marginalDomain_convex_comb_gt hα₀ hα hsum hlam htau htau1
  have hp := hle p (interior_subset hp_int)
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-5 : ℤ) := by norm_num
  linarith

/-- Curried two-variable form of `not_forall_convex_comb_le_logb_muMinus`. -/
theorem not_forall_prod_convex_comb_le_logb_muMinus {r : ℕ} {α₀ : ℝ} {α lam tau : Fin r → ℝ}
    (hα₀ : 0 ≤ α₀) (hα : ∀ j, 0 ≤ α j) (hsum : α₀ + ∑ j : Fin r, α j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1) :
    ¬ ∀ x y : ℝ, (x, y) ∈ marginalDomain muMinus →
      α₀ * qBound x y + ∑ j : Fin r, α j * wBound (lam j) (tau j) x y ≤ Real.logb 2 muMinus :=
  fun hle ↦ not_forall_convex_comb_le_logb_muMinus hα₀ hα hsum hlam htau htau1
    fun p hp ↦ hle p.1 p.2 hp

/-- Monotonicity generalization: for every `rho` satisfying `0 < rho` and `rho ≤ muMinus`, no
finite convex combination of `qBound` and `wBound lam tau` (`0 ≤ lam ≤ tau ≤ 1`) can be bounded
above by `Real.logb 2 rho` everywhere on `marginalDomain rho`. -/
theorem not_forall_convex_comb_le_logb_of_le_muMinus {rho : ℝ} (hrho : 0 < rho)
    (hle_mu : rho ≤ muMinus) {r : ℕ} {α₀ : ℝ} {α lam tau : Fin r → ℝ}
    (hα₀ : 0 ≤ α₀) (hα : ∀ j, 0 ≤ α j) (hsum : α₀ + ∑ j : Fin r, α j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1) :
    ¬ ∀ p ∈ marginalDomain rho,
      α₀ * qBound p.1 p.2 + ∑ j : Fin r, α j * wBound (lam j) (tau j) p.1 p.2 ≤
        Real.logb 2 rho := by
  intro hle
  refine not_forall_convex_comb_le_logb_muMinus hα₀ hα hsum hlam htau htau1 fun p hp ↦ ?_
  rcases mem_marginalDomain.mp hp with ⟨hx, hy, hprod⟩
  have hmu_pos : 0 < muMinus := zero_lt_one.trans one_lt_muMinus
  have hinv_le : muMinus⁻¹ ≤ rho⁻¹ := (inv_le_inv₀ hmu_pos hrho).mpr hle_mu
  have hmem_rho : p ∈ marginalDomain rho :=
    mem_marginalDomain.mpr ⟨hx, hy, hprod.trans hinv_le⟩
  exact (hle p hmem_rho).trans ((Real.logb_le_logb one_lt_two hrho hmu_pos).mpr hle_mu)

end ObstructionVerification

end Papers.arxiv_2610_03851

end
