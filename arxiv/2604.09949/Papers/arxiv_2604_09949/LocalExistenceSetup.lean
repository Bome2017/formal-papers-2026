module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.LocalExistenceHelper

/-!
# Picard Iteration Setup and Forcing Estimates for Local Parabolic Existence

Defines the velocity potential, nonlinear forcing, strip smoothness and `W^{1,1} \cap W^{1,\infty}`
ball predicates, clamped unit-viscosity Picard map, higher-derivative Leibniz decompositions,
heat-Duhamel derivative-splitting identities, and `L^1 \cap L^\infty` forcing bounds supporting
`Papers.arxiv_2604_09949.LocalExistencePicard` and `Papers.arxiv_2604_09949.LocalExistence`.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`), supporting the standard 1D parabolic well-posedness and
  continuation restart used in Section 4 and Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval NNReal ENNReal

section PicardAlgebra

/-- Velocity potential `V(t, x) = ∫ y in 0..x, (aPos t y + aNeg t y)`. -/
def velOf (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)

/-- Evaluation lemma for `velOf`. -/
@[simp]
theorem velOf_apply (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) :
    velOf aPos aNeg t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y) := by rfl

/-- Nonlinear forcing `a^2 - β V a_x` for unit-viscosity Picard iteration (`β = 1` two-channel,
`β = 0` scalar Fujita). -/
def picardForcing (β : ℝ) (a V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  a t x ^ 2 - β * V t x * deriv (a t) x

/-- Evaluation lemma for `picardForcing`. -/
@[simp]
theorem picardForcing_apply (β : ℝ) (a V : ℝ → ℝ → ℝ) (t x : ℝ) :
    picardForcing β a V t x = a t x ^ 2 - β * V t x * deriv (a t) x := by rfl

/-- Lower-order Leibniz remainder of `iteratedDeriv m (picardForcing β a V t) x` after isolating
`-β * V t x * iteratedDeriv (m + 1) (a t) x`. -/
def lowerForcing (β : ℝ) (m : ℕ) (aPos aNeg a : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * iteratedDeriv i (a t) x * iteratedDeriv (m - i) (a t) x) -
    β * ∑ j ∈ Finset.range m,
      (m.choose (j + 1) : ℝ) *
        (iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x) *
        iteratedDeriv (m - j) (a t) x

/-- Definitional formula for `lowerForcing`. -/
theorem lowerForcing_def (β : ℝ) (m : ℕ) (aPos aNeg a : ℝ → ℝ → ℝ) (t x : ℝ) :
    lowerForcing β m aPos aNeg a t x =
      (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * iteratedDeriv i (a t) x * iteratedDeriv (m - i) (a t) x) -
        β * ∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) *
            (iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x) *
            iteratedDeriv (m - j) (a t) x := by rfl

/-- Strip spatial smoothness predicate on `[0, δ] × ℝ`: every time slice is `C^\infty`, and every
spatial derivative of every order is jointly continuous and uniformly bounded on `[0, δ] × ℝ`. -/
def IsStripSmooth (δ : ℝ) (a : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 δ, ContDiff ℝ (⊤ : ℕ∞) (a t)) ∧
  (∀ k : ℕ, ContinuousOn (Function.uncurry fun t x ↦ iteratedDeriv k (a t) x) (Icc 0 δ ×ˢ univ)) ∧
  (∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ, |iteratedDeriv k (a t) x| ≤ M)

/-- Unfolding equivalence for `IsStripSmooth`. -/
@[simp]
theorem isStripSmooth_iff (δ : ℝ) (a : ℝ → ℝ → ℝ) :
    IsStripSmooth δ a ↔
      (∀ t ∈ Icc 0 δ, ContDiff ℝ (⊤ : ℕ∞) (a t)) ∧
      (∀ k : ℕ,
        ContinuousOn (Function.uncurry fun t x ↦ iteratedDeriv k (a t) x) (Icc 0 δ ×ˢ univ)) ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ, |iteratedDeriv k (a t) x| ≤ M) := by rfl

/-- Uniform `W^{1,1} ∩ W^{1,\infty}` ball predicate on `[0, δ]` for a pair `(aPos, aNeg)`. -/
def InStripBall (δ R : ℝ) (aPos aNeg : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 δ,
    (∀ x, |aPos t x| ≤ R ∧ |aNeg t x| ≤ R) ∧
    (Integrable (aPos t) ∧ ∫ x, |aPos t x| ≤ R) ∧
    (Integrable (aNeg t) ∧ ∫ x, |aNeg t x| ≤ R) ∧
    (∀ x, |deriv (aPos t) x| ≤ R ∧ |deriv (aNeg t) x| ≤ R) ∧
    (Integrable (deriv (aPos t)) ∧ ∫ x, |deriv (aPos t) x| ≤ R) ∧
    (Integrable (deriv (aNeg t)) ∧ ∫ x, |deriv (aNeg t) x| ≤ R)

/-- Unfolding equivalence for `InStripBall`. -/
@[simp]
theorem inStripBall_iff (δ R : ℝ) (aPos aNeg : ℝ → ℝ → ℝ) :
    InStripBall δ R aPos aNeg ↔
      ∀ t ∈ Icc 0 δ,
        (∀ x, |aPos t x| ≤ R ∧ |aNeg t x| ≤ R) ∧
        (Integrable (aPos t) ∧ ∫ x, |aPos t x| ≤ R) ∧
        (Integrable (aNeg t) ∧ ∫ x, |aNeg t x| ≤ R) ∧
        (∀ x, |deriv (aPos t) x| ≤ R ∧ |deriv (aNeg t) x| ≤ R) ∧
        (Integrable (deriv (aPos t)) ∧ ∫ x, |deriv (aPos t) x| ≤ R) ∧
        (Integrable (deriv (aNeg t)) ∧ ∫ x, |deriv (aNeg t) x| ≤ R) := by rfl

/-- One step of the clamped unit-viscosity Picard map. -/
def picardStep {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ)
    (u : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  let V := velOf u.1 u.2
  let fPos := clampTime hδ (picardForcing β u.1 V)
  let fNeg := clampTime hδ (picardForcing β u.2 V)
  (fun t x ↦ TauCeti.heatCauchyPotential aPos₀ t x + TauCeti.heatDuhamelPotential fPos t x,
   fun t x ↦ TauCeti.heatCauchyPotential aNeg₀ t x + TauCeti.heatDuhamelPotential fNeg t x)

/-- Picard iterate sequence starting from constant-in-time `(aPos₀, aNeg₀)`. -/
def picardSeq {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) :
    ℕ → (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)
  | 0 => (fun _ x ↦ aPos₀ x, fun _ x ↦ aNeg₀ x)
  | n + 1 => picardStep hδ β aPos₀ aNeg₀ (picardSeq hδ β aPos₀ aNeg₀ n)

/-- Evaluation lemma for `picardStep`. -/
@[simp]
theorem picardStep_apply {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ)
    (u : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :
    picardStep hδ β aPos₀ aNeg₀ u =
      (fun t x ↦ TauCeti.heatCauchyPotential aPos₀ t x +
        TauCeti.heatDuhamelPotential (clampTime hδ (picardForcing β u.1 (velOf u.1 u.2))) t x,
       fun t x ↦ TauCeti.heatCauchyPotential aNeg₀ t x +
        TauCeti.heatDuhamelPotential (clampTime hδ (picardForcing β u.2 (velOf u.1 u.2))) t x) := by
  rfl

/-- Base case evaluation lemma for `picardSeq`. -/
@[simp]
theorem picardSeq_zero {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) :
    picardSeq hδ β aPos₀ aNeg₀ 0 = (fun _ x ↦ aPos₀ x, fun _ x ↦ aNeg₀ x) := by rfl

/-- Step evaluation lemma for `picardSeq`. -/
@[simp]
theorem picardSeq_succ {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (aPos₀ aNeg₀ : ℝ → ℝ) (n : ℕ) :
    picardSeq hδ β aPos₀ aNeg₀ (n + 1) =
      picardStep hδ β aPos₀ aNeg₀ (picardSeq hδ β aPos₀ aNeg₀ n) := by rfl

private lemma clampTime_slice {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ → ℝ) (s : ℝ) :
    clampTime hδ f s = f (Set.projIcc 0 δ hδ s) :=
  funext fun x ↦ clampTime_apply hδ f s x

private lemma continuousOn_finset_sum' {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun q ↦ ∑ i ∈ s, f i q) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun q _ ↦ by simp [Finset.sum_insert ha]

/-- Spatial derivative of `velOf aPos aNeg t` via the fundamental theorem of calculus. -/
theorem hasDerivAt_velOf {aPos aNeg : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : Continuous (aPos t)) (hn : Continuous (aNeg t)) (x : ℝ) :
    HasDerivAt (velOf aPos aNeg t) (aPos t x + aNeg t x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hp.add hn).intervalIntegrable 0 x)
    (hp.add hn).stronglyMeasurable.stronglyMeasurableAtFilter (hp.add hn).continuousAt

/-- Smoothness of `velOf aPos aNeg t` from smoothness of `aPos t` and `aNeg t`. -/
theorem contDiff_velOf {aPos aNeg : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (aPos t)) (hn : ContDiff ℝ (⊤ : ℕ∞) (aNeg t)) :
    ContDiff ℝ (⊤ : ℕ∞) (velOf aPos aNeg t) := by
  have hderiv : deriv (velOf aPos aNeg t) = fun x ↦ aPos t x + aNeg t x :=
    funext fun x ↦ (hasDerivAt_velOf hp.continuous hn.continuous x).deriv
  have hdiff : Differentiable ℝ (velOf aPos aNeg t) :=
    fun x ↦ (hasDerivAt_velOf hp.continuous hn.continuous x).differentiableAt
  rw [contDiff_infty]
  intro N
  cases N with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ N =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hderiv]
    exact (hp.add hn).of_le (by simp)

/-- Higher spatial derivatives of `velOf aPos aNeg t`. -/
theorem iteratedDeriv_succ_velOf {aPos aNeg : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (aPos t)) (hn : ContDiff ℝ (⊤ : ℕ∞) (aNeg t)) (j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (velOf aPos aNeg t) x =
      iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x := by
  have hderiv : deriv (velOf aPos aNeg t) = fun y ↦ aPos t y + aNeg t y :=
    funext fun y ↦ (hasDerivAt_velOf hp.continuous hn.continuous y).deriv
  rw [iteratedDeriv_succ', hderiv]
  exact iteratedDeriv_fun_add (hp.of_le (by simp)).contDiffAt (hn.of_le (by simp)).contDiffAt

/-- Leibniz decomposition of `iteratedDeriv m (picardForcing β a (velOf aPos aNeg) t)` isolating
the top-order transport term `-β * V * D^{m+1} a`. -/
theorem iteratedDeriv_picardForcing_eq {β : ℝ} {aPos aNeg a : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (aPos t)) (hn : ContDiff ℝ (⊤ : ℕ∞) (aNeg t))
    (ha : ContDiff ℝ (⊤ : ℕ∞) (a t)) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (picardForcing β a (velOf aPos aNeg) t) x =
      -(β * velOf aPos aNeg t x * iteratedDeriv (m + 1) (a t) x) +
        lowerForcing β m aPos aNeg a t x := by
  have hV : ContDiff ℝ (⊤ : ℕ∞) (velOf aPos aNeg t) := contDiff_velOf hp hn
  have hda : ContDiff ℝ (⊤ : ℕ∞) (deriv (a t)) := (contDiff_infty_iff_deriv.mp ha).2
  have hfun : picardForcing β a (velOf aPos aNeg) t =
      fun y ↦ a t y * a t y - β * (velOf aPos aNeg t y * deriv (a t) y) := by
    funext y; simp [picardForcing, sq, mul_assoc]
  rw [hfun]
  have hsq_cd : ContDiffAt ℝ m (fun y ↦ a t y * a t y) x :=
    ((ha.mul ha).of_le (by simp)).contDiffAt
  have htr_cd : ContDiffAt ℝ m (fun y ↦ β * (velOf aPos aNeg t y * deriv (a t) y)) x :=
    ((contDiff_const.mul (hV.mul hda)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub hsq_cd htr_cd,
    iteratedDeriv_fun_mul (ha.of_le (by simp)).contDiffAt (ha.of_le (by simp)).contDiffAt,
    iteratedDeriv_const_mul_field]
  have htr_expand :
      iteratedDeriv m (fun y ↦ velOf aPos aNeg t y * deriv (a t) y) x =
        velOf aPos aNeg t x * iteratedDeriv (m + 1) (a t) x +
          ∑ j ∈ Finset.range m,
            (m.choose (j + 1) : ℝ) *
              (iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x) *
              iteratedDeriv (m - j) (a t) x := by
    rw [iteratedDeriv_fun_mul (hV.of_le (by simp)).contDiffAt (hda.of_le (by simp)).contDiffAt,
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      ← iteratedDeriv_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    rw [iteratedDeriv_succ_velOf hp hn j x, show m - (j + 1) + 1 = m - j by omega]
  rw [htr_expand, lowerForcing]
  ring

/-- Strip smoothness of `velOf aPos aNeg` on `[0, δ] × ℝ`. -/
theorem isStripSmooth_velOf {δ R : ℝ} (hδ : 0 ≤ δ) {aPos aNeg : ℝ → ℝ → ℝ}
    (hp : IsStripSmooth δ aPos) (hn : IsStripSmooth δ aNeg)
    (hL1 : ∀ t ∈ Icc 0 δ, Integrable (aPos t) ∧ ∫ x, |aPos t x| ≤ R ∧
      Integrable (aNeg t) ∧ ∫ x, |aNeg t x| ≤ R) :
    IsStripSmooth δ (velOf aPos aNeg) := by
  refine ⟨fun t ht ↦ contDiff_velOf (hp.1 t ht) (hn.1 t ht), fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero =>
      obtain ⟨Mp, hMp⟩ := hp.2.2 0
      obtain ⟨Mn, hMn⟩ := hn.2.2 0
      have hcont : ContinuousOn (Function.uncurry fun t x ↦ aPos t x + aNeg t x)
          (Icc 0 δ ×ˢ univ) :=
        ((hp.2.1 0).add (hn.2.1 0)).congr fun q _ ↦ by
          simp [Function.uncurry_def, iteratedDeriv_zero]
      have hM : ∀ t ∈ Icc 0 δ, ∀ y, |aPos t y + aNeg t y| ≤ Mp + Mn := fun t ht y ↦
        (abs_add_le _ _).trans (add_le_add
          (by simpa [iteratedDeriv_zero] using hMp t ht y)
          (by simpa [iteratedDeriv_zero] using hMn t ht y))
      simpa [Function.uncurry_def, iteratedDeriv_zero, velOf] using
        continuousOn_intervalIntegral_zero hδ hcont hM
    | succ k =>
      refine ((hp.2.1 k).add (hn.2.1 k)).congr fun q hq ↦ ?_
      exact iteratedDeriv_succ_velOf (hp.1 q.1 hq.1) (hn.1 q.1 hq.1) k q.2
  · cases k with
    | zero =>
      refine ⟨2 * R, fun t ht x ↦ ?_⟩
      obtain ⟨hpI, hpR, hnI, hnR⟩ := hL1 t ht
      rw [iteratedDeriv_zero, velOf]
      calc |∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)|
          ≤ ∫ y, |aPos t y + aNeg t y| :=
            abs_intervalIntegral_zero_le_integral_abs (hpI.add hnI) x
        _ ≤ ∫ y, (|aPos t y| + |aNeg t y|) :=
            integral_mono (hpI.add hnI).abs (hpI.abs.add hnI.abs) fun y ↦ abs_add_le _ _
        _ = (∫ y, |aPos t y|) + ∫ y, |aNeg t y| := integral_add hpI.abs hnI.abs
        _ ≤ R + R := add_le_add hpR hnR
        _ = 2 * R := by ring
    | succ k =>
      obtain ⟨Mp, hMp⟩ := hp.2.2 k
      obtain ⟨Mn, hMn⟩ := hn.2.2 k
      refine ⟨Mp + Mn, fun t ht x ↦ ?_⟩
      rw [iteratedDeriv_succ_velOf (hp.1 t ht) (hn.1 t ht) k x]
      exact (abs_add_le _ _).trans (add_le_add (hMp t ht x) (hMn t ht x))

/-- Strip smoothness of the nonlinear forcing `picardForcing β a (velOf aPos aNeg)`. -/
theorem isStripSmooth_picardForcing {δ R : ℝ} (hδ : 0 ≤ δ) (β : ℝ)
    {aPos aNeg a : ℝ → ℝ → ℝ}
    (hp : IsStripSmooth δ aPos) (hn : IsStripSmooth δ aNeg) (ha : IsStripSmooth δ a)
    (hL1 : ∀ t ∈ Icc 0 δ, Integrable (aPos t) ∧ ∫ x, |aPos t x| ≤ R ∧
      Integrable (aNeg t) ∧ ∫ x, |aNeg t x| ≤ R) :
    IsStripSmooth δ (picardForcing β a (velOf aPos aNeg)) := by
  have hV := isStripSmooth_velOf hδ hp hn hL1
  refine ⟨fun t ht ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hda : ContDiff ℝ (⊤ : ℕ∞) (deriv (a t)) := (contDiff_infty_iff_deriv.mp (ha.1 t ht)).2
    have hfun : picardForcing β a (velOf aPos aNeg) t =
        fun y ↦ a t y ^ 2 - β * velOf aPos aNeg t y * deriv (a t) y := rfl
    rw [hfun]
    exact ((ha.1 t ht).pow 2).sub ((contDiff_const.mul (hV.1 t ht)).mul hda)
  · have hlower_cont : ContinuousOn
        (Function.uncurry fun t x ↦ lowerForcing β m aPos aNeg a t x) (Icc 0 δ ×ˢ univ) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * iteratedDeriv i (a q.1) q.2 *
            iteratedDeriv (m - i) (a q.1) q.2) (Icc 0 δ ×ˢ univ) :=
        continuousOn_finset_sum' _ fun i _ ↦
          (continuousOn_const.mul (ha.2.1 i)).mul (ha.2.1 (m - i))
      have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ ∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) *
            (iteratedDeriv j (aPos q.1) q.2 + iteratedDeriv j (aNeg q.1) q.2) *
            iteratedDeriv (m - j) (a q.1) q.2) (Icc 0 δ ×ˢ univ) :=
        continuousOn_finset_sum' _ fun j _ ↦
          (continuousOn_const.mul ((hp.2.1 j).add (hn.2.1 j))).mul (ha.2.1 (m - j))
      exact h1.sub (continuousOn_const.mul h2)
    have hV0_cont : ContinuousOn (fun q : ℝ × ℝ ↦ velOf aPos aNeg q.1 q.2) (Icc 0 δ ×ˢ univ) :=
      (hV.2.1 0).congr fun q _ ↦ by simp [Function.uncurry_def, iteratedDeriv_zero]
    have htop_cont : ContinuousOn (fun q : ℝ × ℝ ↦
        -(β * velOf aPos aNeg q.1 q.2 * iteratedDeriv (m + 1) (a q.1) q.2)) (Icc 0 δ ×ˢ univ) :=
      ((continuousOn_const.mul hV0_cont).mul (ha.2.1 (m + 1))).neg
    refine (htop_cont.add hlower_cont).congr fun q hq ↦ ?_
    exact iteratedDeriv_picardForcing_eq (hp.1 q.1 hq.1) (hn.1 q.1 hq.1) (ha.1 q.1 hq.1) m q.2
  · choose Ma hMa using ha.2.2
    choose Mp hMp using hp.2.2
    choose Mn hMn using hn.2.2
    obtain ⟨MV, hMV⟩ := hV.2.2 0
    refine ⟨|β| * max MV 0 * max (Ma (m + 1)) 0 +
        (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * max (Ma i) 0 * max (Ma (m - i)) 0) +
        |β| * ∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) * (max (Mp j) 0 + max (Mn j) 0) * max (Ma (m - j)) 0,
      fun t ht x ↦ ?_⟩
    rw [iteratedDeriv_picardForcing_eq (hp.1 t ht) (hn.1 t ht) (ha.1 t ht) m x, lowerForcing]
    have htop : |-(β * velOf aPos aNeg t x * iteratedDeriv (m + 1) (a t) x)| ≤
        |β| * max MV 0 * max (Ma (m + 1)) 0 := by
      rw [abs_neg, abs_mul, abs_mul]
      have hV0 : |velOf aPos aNeg t x| ≤ max MV 0 := by
        have h1 : |velOf aPos aNeg t x| ≤ MV := by simpa [iteratedDeriv_zero] using hMV t ht x
        exact h1.trans (le_max_left _ _)
      have ha1 : |iteratedDeriv (m + 1) (a t) x| ≤ max (Ma (m + 1)) 0 :=
        (hMa (m + 1) t ht x).trans (le_max_left _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hV0 (abs_nonneg β)) ha1 (abs_nonneg _)
        (mul_nonneg (abs_nonneg β) (le_max_right _ _))
    have hs1 : |∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (a t) x * iteratedDeriv (m - i) (a t) x| ≤
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * max (Ma i) 0 * max (Ma (m - i)) 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((hMa i t ht x).trans (le_max_left _ _)) (Nat.cast_nonneg _))
        ((hMa (m - i) t ht x).trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hs2 : |β * ∑ j ∈ Finset.range m,
        (m.choose (j + 1) : ℝ) *
          (iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x) *
          iteratedDeriv (m - j) (a t) x| ≤
        |β| * ∑ j ∈ Finset.range m,
          (m.choose (j + 1) : ℝ) * (max (Mp j) 0 + max (Mn j) 0) * max (Ma (m - j)) 0 := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg β)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsum : |iteratedDeriv j (aPos t) x + iteratedDeriv j (aNeg t) x| ≤
          max (Mp j) 0 + max (Mn j) 0 :=
        (abs_add_le _ _).trans (add_le_add ((hMp j t ht x).trans (le_max_left _ _))
          ((hMn j t ht x).trans (le_max_left _ _)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
        ((hMa (m - j) t ht x).trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    have htri := (abs_add_le _ _).trans (add_le_add htop ((abs_sub _ _).trans (add_le_add hs1 hs2)))
    linarith

/-- Global smoothness, continuity, and boundedness of all spatial derivatives of
`clampTime hδ f`. -/
theorem clampTime_isStripSmooth_props {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ → ℝ}
    (hf : IsStripSmooth δ f) :
    (∀ s, ContDiff ℝ (⊤ : ℕ∞) (clampTime hδ f s)) ∧
    (∀ k, Continuous (Function.uncurry fun s x ↦ iteratedDeriv k (clampTime hδ f s) x)) ∧
    (∀ k, ∃ M, ∀ s x, |iteratedDeriv k (clampTime hδ f s) x| ≤ M) := by
  refine ⟨fun s ↦ by rw [clampTime_slice]; exact hf.1 _ (Set.projIcc 0 δ hδ s).2,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · refine (continuous_clampTime hδ (hf.2.1 k)).congr fun p ↦ ?_
    simp [Function.uncurry_def, clampTime_slice]
  · obtain ⟨M, hM⟩ := hf.2.2 k
    exact ⟨M, fun s x ↦ by rw [clampTime_slice]; exact hM _ (Set.projIcc 0 δ hδ s).2 x⟩

/-- Strip smoothness and derivative commutation for
`heatCauchyPotential g + heatDuhamelPotential f`. -/
theorem isStripSmooth_heatCauchy_add_duhamel {δ : ℝ} (hδ : 0 ≤ δ)
    {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_bdd : ∀ k, ∃ C, ∀ x, |iteratedDeriv k g x| ≤ C)
    (hf : IsStripSmooth δ f) :
    IsStripSmooth δ (fun t x ↦ TauCeti.heatCauchyPotential g t x +
        TauCeti.heatDuhamelPotential (clampTime hδ f) t x) ∧
      ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
        iteratedDeriv k (fun x ↦ TauCeti.heatCauchyPotential g t x +
            TauCeti.heatDuhamelPotential (clampTime hδ f) t x) =
          fun x ↦ TauCeti.heatCauchyPotential (iteratedDeriv k g) t x +
            TauCeti.heatDuhamelPotential
              (fun s ↦ iteratedDeriv k (clampTime hδ f s)) t x := by
  obtain ⟨hf_cd, hf_cont, hf_bdd⟩ := clampTime_isStripSmooth_props hδ hf
  obtain ⟨hd_cd, hd_iter, hd_cont⟩ :=
    contDiff_and_iteratedDeriv_heatDuhamelPotential hf_cd hf_cont hf_bdd
  have hc_iter : ∀ (t : ℝ) (m : ℕ),
      ContDiff ℝ m (TauCeti.heatCauchyPotential g t) ∧
        ∀ j ≤ m, iteratedDeriv j (TauCeti.heatCauchyPotential g t) =
          TauCeti.heatCauchyPotential (iteratedDeriv j g) t := fun t m ↦
    iteratedDeriv_heatCauchyPotential (hg_cd.of_le (by simp)) (fun j _ ↦ hg_bdd j) t
  have hc_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (TauCeti.heatCauchyPotential g t) := fun t ↦
    contDiff_infty.mpr fun m ↦ (hc_iter t m).1
  have hiter_sum : ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
      iteratedDeriv k (fun x ↦ TauCeti.heatCauchyPotential g t x +
          TauCeti.heatDuhamelPotential (clampTime hδ f) t x) =
        fun x ↦ TauCeti.heatCauchyPotential (iteratedDeriv k g) t x +
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (clampTime hδ f s)) t x := by
    intro t ht k
    funext x
    rw [iteratedDeriv_fun_add ((hc_cd t).of_le (by simp)).contDiffAt
      ((hd_cd t ht.1).of_le (by simp)).contDiffAt,
      congrFun ((hc_iter t k).2 k le_rfl) x, congrFun (hd_iter t ht.1 k) x]
  refine ⟨⟨fun t ht ↦ (hc_cd t).add (hd_cd t ht.1), fun k ↦ ?_, fun k ↦ ?_⟩, hiter_sum⟩
  · obtain ⟨Ck, hCk⟩ := hg_bdd k
    have hc_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (iteratedDeriv k g) p.1 p.2)
        (Icc 0 δ ×ˢ univ) :=
      (TauCeti.continuous_heatCauchyPotential (hg_cd.continuous_iteratedDeriv k (by simp))
        (fun x ↦ by rw [Real.norm_eq_abs]; exact hCk x)).continuousOn
    have hd_cont' : ContinuousOn
        (fun p : ℝ × ℝ ↦
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (clampTime hδ f s)) p.1 p.2)
        (Icc 0 δ ×ˢ univ) := by
      have hsub : Icc 0 δ ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
        prod_mono (fun _ h ↦ h.1) Subset.rfl
      refine ((hd_cont k).mono hsub).congr fun p hp ↦ ?_
      exact (congrFun (hd_iter p.1 hp.1.1 k) p.2).symm
    refine (hc_cont.add hd_cont').congr fun p hp ↦ ?_
    exact congrFun (hiter_sum p.1 hp.1 k) p.2
  · obtain ⟨Ck, hCk⟩ := hg_bdd k
    obtain ⟨Mk, hMk⟩ := hf_bdd k
    refine ⟨max Ck 0 + max Mk 0 * δ, fun t ht x ↦ ?_⟩
    rw [congrFun (hiter_sum t ht k) x]
    have h1 : |TauCeti.heatCauchyPotential (iteratedDeriv k g) t x| ≤ max Ck 0 := by
      have h1' := TauCeti.norm_heatCauchyPotential_le (E := ℝ)
        (g := iteratedDeriv k g) (M := max Ck 0)
        (fun y ↦ by rw [Real.norm_eq_abs]; exact (hCk y).trans (le_max_left _ _)) t x
      rwa [Real.norm_eq_abs] at h1'
    have h2 : |TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (clampTime hδ f s)) t x| ≤
        max Mk 0 * δ := by
      have h2' := TauCeti.norm_heatDuhamelPotential_le (E := ℝ)
        (f := fun s ↦ iteratedDeriv k (clampTime hδ f s)) (M := max Mk 0) ht.1
        (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact (hMk s y).trans (le_max_left _ _)) x
      rw [Real.norm_eq_abs] at h2'
      exact h2'.trans (mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Derivative-splitting formula placing `m` derivatives on the forcing and one derivative on the
heat Duhamel kernel to avoid derivative loss in higher-order Picard estimates. -/
theorem iteratedDeriv_succ_heatCauchy_add_duhamel {δ : ℝ} (hδ : 0 ≤ δ)
    {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_bdd : ∀ k, ∃ C, ∀ x, |iteratedDeriv k g x| ≤ C)
    (hf : IsStripSmooth δ f) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    iteratedDeriv (m + 1) (fun x ↦ TauCeti.heatCauchyPotential g t x +
        TauCeti.heatDuhamelPotential (clampTime hδ f) t x) =
      fun x ↦ TauCeti.heatCauchyPotential (iteratedDeriv (m + 1) g) t x +
        deriv (TauCeti.heatDuhamelPotential
          (fun s ↦ iteratedDeriv m (clampTime hδ f s)) t) x := by
  obtain ⟨hf_cd, hf_cont, hf_bdd⟩ := clampTime_isStripSmooth_props hδ hf
  obtain ⟨hd_cd, hd_iter, -⟩ :=
    contDiff_and_iteratedDeriv_heatDuhamelPotential hf_cd hf_cont hf_bdd
  have hc_iter := iteratedDeriv_heatCauchyPotential (m := m + 1)
    (hg_cd.of_le (by simp)) (fun j _ ↦ hg_bdd j) t
  have hc_m_diff : Differentiable ℝ (TauCeti.heatCauchyPotential (iteratedDeriv m g) t) := by
    rw [← hc_iter.2 m (Nat.le_succ m)]
    exact hc_iter.1.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
  have hd_m_diff : Differentiable ℝ
      (TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv m (clampTime hδ f s)) t) := by
    rw [← hd_iter t ht.1 m]
    exact (hd_cd t ht.1).differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (by simp))
  have hm := (isStripSmooth_heatCauchy_add_duhamel hδ hg_cd hg_bdd hf).2 t ht m
  funext x
  rw [iteratedDeriv_succ, hm, deriv_fun_add (hc_m_diff x) (hd_m_diff x)]
  congr 1
  rw [← hc_iter.2 m (Nat.le_succ m), ← iteratedDeriv_succ, hc_iter.2 (m + 1) le_rfl]

/-- Subtraction formula for the `(m + 1)`-st spatial derivative of two Picard iterates sharing the
same initial datum `g`. -/
theorem iteratedDeriv_succ_duhamel_sub {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ}
    {f₁ f₀ : ℝ → ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_bdd : ∀ k, ∃ C, ∀ x, |iteratedDeriv k g x| ≤ C)
    (hf₁ : IsStripSmooth δ f₁) (hf₀ : IsStripSmooth δ f₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    (fun x ↦ iteratedDeriv (m + 1) (fun y ↦ TauCeti.heatCauchyPotential g t y +
          TauCeti.heatDuhamelPotential (clampTime hδ f₁) t y) x -
        iteratedDeriv (m + 1) (fun y ↦ TauCeti.heatCauchyPotential g t y +
          TauCeti.heatDuhamelPotential (clampTime hδ f₀) t y) x) =
      deriv (TauCeti.heatDuhamelPotential
        (fun s y ↦ iteratedDeriv m (clampTime hδ f₁ s) y -
          iteratedDeriv m (clampTime hδ f₀ s) y) t) := by
  have h1 := iteratedDeriv_succ_heatCauchy_add_duhamel hδ hg_cd hg_bdd hf₁ m ht
  have h0 := iteratedDeriv_succ_heatCauchy_add_duhamel hδ hg_cd hg_bdd hf₀ m ht
  obtain ⟨hf₁_cd, hf₁_cont, hf₁_bdd⟩ := clampTime_isStripSmooth_props hδ hf₁
  obtain ⟨hf₀_cd, hf₀_cont, hf₀_bdd⟩ := clampTime_isStripSmooth_props hδ hf₀
  obtain ⟨hd₁_cd, hd₁_iter, -⟩ :=
    contDiff_and_iteratedDeriv_heatDuhamelPotential hf₁_cd hf₁_cont hf₁_bdd
  obtain ⟨hd₀_cd, hd₀_iter, -⟩ :=
    contDiff_and_iteratedDeriv_heatDuhamelPotential hf₀_cd hf₀_cont hf₀_bdd
  have hd₁_diff : Differentiable ℝ
      (TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv m (clampTime hδ f₁ s)) t) := by
    rw [← hd₁_iter t ht.1 m]
    exact (hd₁_cd t ht.1).differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (by simp))
  have hd₀_diff : Differentiable ℝ
      (TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv m (clampTime hδ f₀ s)) t) := by
    rw [← hd₀_iter t ht.1 m]
    exact (hd₀_cd t ht.1).differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (by simp))
  obtain ⟨M₁, hM₁⟩ := hf₁_bdd m
  obtain ⟨M₀, hM₀⟩ := hf₀_bdd m
  have hsub_fn : (fun y ↦
      TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv m (clampTime hδ f₁ s)) t y -
      TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv m (clampTime hδ f₀ s)) t y) =
      TauCeti.heatDuhamelPotential
        (fun s y ↦ iteratedDeriv m (clampTime hδ f₁ s) y -
          iteratedDeriv m (clampTime hδ f₀ s) y) t :=
    funext fun y ↦ heatDuhamelPotential_sub (hf₁_cont m) hM₁ (hf₀_cont m) hM₀ ht.1 y
  funext x
  rw [congrFun h1 x, congrFun h0 x, add_sub_add_left_eq_sub,
    ← deriv_fun_sub (hd₁_diff x) (hd₀_diff x), hsub_fn]

end PicardAlgebra

section PicardForcingBounds

/-- Pointwise and `L¹` bounds on `picardForcing β a (velOf aPos aNeg) t` inside the `R`-ball. -/
theorem forcing_bounds_in_ball {R β : ℝ} (hR : 0 ≤ R) (hβ : |β| ≤ 1)
    {aPos aNeg a : ℝ → ℝ → ℝ} {t : ℝ}
    (hV_bdd : ∀ y, |velOf aPos aNeg t y| ≤ 2 * R)
    (ha_inf : ∀ y, |a t y| ≤ R) (ha_L1 : Integrable (a t) ∧ ∫ y, |a t y| ≤ R)
    (hd_inf : ∀ y, |deriv (a t) y| ≤ R)
    (hd_L1 : Integrable (deriv (a t)) ∧ ∫ y, |deriv (a t) y| ≤ R)
    (hf_cont : Continuous (picardForcing β a (velOf aPos aNeg) t)) :
    (∀ y, |picardForcing β a (velOf aPos aNeg) t y| ≤ 3 * R ^ 2) ∧
    (Integrable (picardForcing β a (velOf aPos aNeg) t) ∧
      ∫ y, |picardForcing β a (velOf aPos aNeg) t y| ≤ 3 * R ^ 2) := by
  have hpt : ∀ y, |picardForcing β a (velOf aPos aNeg) t y| ≤
      R * |a t y| + 2 * R * |deriv (a t) y| := fun y ↦ by
    rw [picardForcing]
    have h1 : |a t y ^ 2| ≤ R * |a t y| := by
      rw [sq, abs_mul]
      exact mul_le_mul_of_nonneg_right (ha_inf y) (abs_nonneg _)
    have h2 : |β * velOf aPos aNeg t y * deriv (a t) y| ≤ 2 * R * |deriv (a t) y| := by
      rw [abs_mul, abs_mul]
      have hβV : |β| * |velOf aPos aNeg t y| ≤ 2 * R := by
        calc |β| * |velOf aPos aNeg t y|
            ≤ 1 * (2 * R) := mul_le_mul hβ (hV_bdd y) (abs_nonneg _) zero_le_one
          _ = 2 * R := one_mul _
      exact mul_le_mul_of_nonneg_right hβV (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hinf : ∀ y, |picardForcing β a (velOf aPos aNeg) t y| ≤ 3 * R ^ 2 := fun y ↦ by
    calc |picardForcing β a (velOf aPos aNeg) t y|
        ≤ R * |a t y| + 2 * R * |deriv (a t) y| := hpt y
      _ ≤ R * R + 2 * R * R := add_le_add (mul_le_mul_of_nonneg_left (ha_inf y) hR)
          (mul_le_mul_of_nonneg_left (hd_inf y) (by positivity))
      _ = 3 * R ^ 2 := by ring
  have hdom : Integrable (fun y ↦ R * |a t y| + 2 * R * |deriv (a t) y|) :=
    (ha_L1.1.abs.const_mul R).add (hd_L1.1.abs.const_mul (2 * R))
  have hint : Integrable (picardForcing β a (velOf aPos aNeg) t) :=
    hdom.mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hpt y)
  have hL1 : ∫ y, |picardForcing β a (velOf aPos aNeg) t y| ≤ 3 * R ^ 2 := by
    calc ∫ y, |picardForcing β a (velOf aPos aNeg) t y|
        ≤ ∫ y, (R * |a t y| + 2 * R * |deriv (a t) y|) := integral_mono hint.abs hdom hpt
      _ = R * (∫ y, |a t y|) + 2 * R * (∫ y, |deriv (a t) y|) := by
          rw [integral_add (ha_L1.1.abs.const_mul R) (hd_L1.1.abs.const_mul (2 * R)),
            integral_const_mul, integral_const_mul]
      _ ≤ R * R + 2 * R * R := add_le_add (mul_le_mul_of_nonneg_left ha_L1.2 hR)
          (mul_le_mul_of_nonneg_left hd_L1.2 (by positivity))
      _ = 3 * R ^ 2 := by ring
  exact ⟨hinf, hint, hL1⟩

/-- Pointwise and `L¹` Lipschitz difference bounds for `picardForcing` inside the `R`-ball. -/
theorem forcing_diff_bounds {R β d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hβ : |β| ≤ 1)
    {a a' V V' : ℝ → ℝ}
    (ha_inf : ∀ y, |a y| ≤ R) (ha'_inf : ∀ y, |a' y| ≤ R)
    (hV_inf : ∀ y, |V y| ≤ 2 * R) (hV_diff : ∀ y, |V' y - V y| ≤ 2 * d)
    (hd'_inf : ∀ y, |deriv a' y| ≤ R) (hd'_L1 : Integrable (deriv a') ∧ ∫ y, |deriv a' y| ≤ R)
    (hda_inf : ∀ y, |a' y - a y| ≤ d)
    (hda_L1 : Integrable (fun y ↦ a' y - a y) ∧ ∫ y, |a' y - a y| ≤ d)
    (hdd_inf : ∀ y, |deriv a' y - deriv a y| ≤ d)
    (hdd_L1 : Integrable (fun y ↦ deriv a' y - deriv a y) ∧ ∫ y, |deriv a' y - deriv a y| ≤ d)
    (hcont : Continuous (fun y ↦
      (a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y))) :
    (∀ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)| ≤ 6 * R * d) ∧
    (Integrable (fun y ↦ (a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)) ∧
      ∫ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)| ≤ 6 * R * d) := by
  have hpt : ∀ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)| ≤
      2 * R * |a' y - a y| + 2 * d * |deriv a' y| + 2 * R * |deriv a' y - deriv a y| := fun y ↦ by
    have hid : (a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y) =
        (a' y + a y) * (a' y - a y) - β * (V' y - V y) * deriv a' y -
          β * V y * (deriv a' y - deriv a y) := by ring
    rw [hid]
    have h1 : |(a' y + a y) * (a' y - a y)| ≤ 2 * R * |a' y - a y| := by
      rw [abs_mul]
      have hsum : |a' y + a y| ≤ 2 * R := by
        linarith [abs_add_le (a' y) (a y), ha'_inf y, ha_inf y]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have h2 : |β * (V' y - V y) * deriv a' y| ≤ 2 * d * |deriv a' y| := by
      rw [abs_mul, abs_mul]
      have hβd : |β| * |V' y - V y| ≤ 2 * d := by
        calc |β| * |V' y - V y|
            ≤ 1 * (2 * d) := mul_le_mul hβ (hV_diff y) (abs_nonneg _) zero_le_one
          _ = 2 * d := one_mul _
      exact mul_le_mul_of_nonneg_right hβd (abs_nonneg _)
    have h3 : |β * V y * (deriv a' y - deriv a y)| ≤ 2 * R * |deriv a' y - deriv a y| := by
      rw [abs_mul, abs_mul]
      have hβV : |β| * |V y| ≤ 2 * R := by
        calc |β| * |V y|
            ≤ 1 * (2 * R) := mul_le_mul hβ (hV_inf y) (abs_nonneg _) zero_le_one
          _ = 2 * R := one_mul _
      exact mul_le_mul_of_nonneg_right hβV (abs_nonneg _)
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    linarith
  have hinf : ∀ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)| ≤
      6 * R * d := fun y ↦ by
    calc |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)|
        ≤ 2 * R * |a' y - a y| + 2 * d * |deriv a' y| + 2 * R * |deriv a' y - deriv a y| := hpt y
      _ ≤ 2 * R * d + 2 * d * R + 2 * R * d := by
          gcongr
          · exact hda_inf y
          · exact hd'_inf y
          · exact hdd_inf y
      _ = 6 * R * d := by ring
  have hint1 : Integrable (fun y ↦ 2 * R * |a' y - a y|) := hda_L1.1.abs.const_mul (2 * R)
  have hint2 : Integrable (fun y ↦ 2 * d * |deriv a' y|) := hd'_L1.1.abs.const_mul (2 * d)
  have hint3 : Integrable (fun y ↦ 2 * R * |deriv a' y - deriv a y|) :=
    hdd_L1.1.abs.const_mul (2 * R)
  have hdom : Integrable (fun y ↦
      2 * R * |a' y - a y| + 2 * d * |deriv a' y| + 2 * R * |deriv a' y - deriv a y|) :=
    (hint1.add hint2).add hint3
  have hint : Integrable (fun y ↦
      (a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)) :=
    hdom.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hpt y)
  have hL1 : ∫ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)| ≤
      6 * R * d := by
    calc ∫ y, |(a' y ^ 2 - β * V' y * deriv a' y) - (a y ^ 2 - β * V y * deriv a y)|
        ≤ ∫ y, (2 * R * |a' y - a y| + 2 * d * |deriv a' y| +
            2 * R * |deriv a' y - deriv a y|) := integral_mono hint.abs hdom hpt
      _ = (∫ y, (2 * R * |a' y - a y| + 2 * d * |deriv a' y|)) +
            ∫ y, 2 * R * |deriv a' y - deriv a y| := integral_add (hint1.add hint2) hint3
      _ = (∫ y, 2 * R * |a' y - a y|) + (∫ y, 2 * d * |deriv a' y|) +
            ∫ y, 2 * R * |deriv a' y - deriv a y| := by rw [integral_add hint1 hint2]
      _ = 2 * R * (∫ y, |a' y - a y|) + 2 * d * (∫ y, |deriv a' y|) +
            2 * R * (∫ y, |deriv a' y - deriv a y|) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 2 * R * d + 2 * d * R + 2 * R * d := by
          gcongr
          · exact hda_L1.2
          · exact hd'_L1.2
          · exact hdd_L1.2
      _ = 6 * R * d := by ring
  exact ⟨hinf, hint, hL1⟩

end PicardForcingBounds

end Papers.arxiv_2604_09949

end
end
