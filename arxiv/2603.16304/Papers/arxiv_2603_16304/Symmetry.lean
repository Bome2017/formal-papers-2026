module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Subsegment

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# First-Toppling Decomposition and Spatial Reflection Invariance

Formalizes two core invariance and factorization principles for stochastic sandpiles with the
uniform toppling rule on finite integer intervals `[[a, b]]`, proved under standard Lean axioms:

1. **First-toppling decomposition**: conditioning on the first toppling instruction `ω (v, 0)` at
   an unstable site `v`, stabilization factors pathwise (`stabilizeState_eq_of_first_topple`) and
   distributionally (`stackMeasure_first_topple_inter`, `stackMeasure_real_first_topple_inter`)
   into a uniform choice in `TopplingDir` (weight `1 / 3`) and an independent post-toppling stack
   `shiftStack (Pi.single v 1) ω`.
2. **Spatial reflection invariance**: reversing the interval `[[a, b]]` via `reflectSite a b` and
   flipping toppling directions via `TopplingDir.flip` preserves `topplingDirMeasure` and
   `stackMeasure a b`, commutes with `runFrom`, `IsLegalFrom`, `IsStable`, and `stabilizeState`,
   and swaps `leftExits` with `rightExits`.

## Main declarations

* `leftExits_single_add`, `rightExits_single_add`, `stabilizeState_eq_of_first_topple`:
  pathwise first-toppling factorization of stabilized configuration, odometer, and boundary exits.
* `stackMeasure_first_topple_inter`, `stackMeasure_real_first_topple_inter`:
  distributional independence and `(1 / 3)`-factorization of the first toppling at site `v`.
* `TopplingDir.flip`, `map_flip_topplingDirMeasure`: direction reflection and measure invariance.
* `reflectSite`, `deltaConfig_comp_reflectSite`, `TopplingDir.vec_flip_reflectSite`:
  interval reflection involution and equivariance of Dirac deltas and toppling vectors.
* `reflectStack`, `measurable_reflectStack`, `map_reflectStack`:
  instruction-stack reflection and invariance of `stackMeasure a b`.
* `runFrom_reflect`, `isLegalFrom_reflect`, `isStable_comp_reflectSite`,
  `stabilizeState_reflect`, `exits_reflect`: pathwise reflection commutation and exit swapping.

## Source correspondence

* `paper.tex`:
  * Section 3.1: first-step toppling decomposition and left-right
    reflection symmetry for boundary exit probabilities and gambler's ruin recurrences.
  * Section 3.2 & Section 4: first-toppling conditioning
    and spatial reflection symmetry on finite integer intervals.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. First-Toppling Decomposition -/

section FirstToppling

private theorem runFrom_shiftStack_eq {a b : ℤ} (ω : StackSpace a b) (η : Config a b)
    (u₀ : Odom a b) (α : List (IntervalSite a b)) :
    runFrom a b ω (η, u₀) α =
      ((runFrom a b (shiftStack u₀ ω) (η, 0) α).1,
        u₀ + (runFrom a b (shiftStack u₀ ω) (η, 0) α).2) := by
  induction α using List.reverseRecOn with
  | nil => simp [runFrom_nil]
  | append_singleton α v ih =>
    have hl : runFrom a b ω (η, u₀) (α ++ [v]) =
        toppleOne a b ω (runFrom a b ω (η, u₀) α) v := by
      rw [runFrom_append]; rfl
    have hr : runFrom a b (shiftStack u₀ ω) (η, 0) (α ++ [v]) =
        toppleOne a b (shiftStack u₀ ω) (runFrom a b (shiftStack u₀ ω) (η, 0) α) v := by
      rw [runFrom_append]; rfl
    rw [hl, hr, ih]
    ext x
    · simp [toppleOne_fst, shiftStack_apply, Pi.add_apply]
    · simp [toppleOne_snd, Pi.add_apply]; abel

private theorem isLegalFrom_shiftStack_iff {a b : ℤ} (ω : StackSpace a b) (η : Config a b)
    (u₀ : Odom a b) (α : List (IntervalSite a b)) :
    IsLegalFrom a b ω (η, u₀) α ↔ IsLegalFrom a b (shiftStack u₀ ω) (η, 0) α := by
  induction α using List.reverseRecOn with
  | nil => simp [isLegalFrom_nil]
  | append_singleton α v ih =>
    rw [isLegalFrom_append, isLegalFrom_append, ih, runFrom_shiftStack_eq]
    simp [isLegalFrom_cons, isLegalFrom_nil]

/-- Splitting off the initial toppling at `v` from `leftExits`. -/
theorem leftExits_single_add {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (v : IntervalSite a b) (u : Odom a b) :
    leftExits hab ω (Pi.single v 1 + u) =
      (if v.1 = a then (ω (v, 0)).deltaL else 0) +
        leftExits hab (shiftStack (Pi.single v 1) ω) u := by
  rw [leftExits_def, leftExits_def]
  by_cases hv : v = leftSite hab
  · subst hv
    simp only [leftSite_val, ↓reduceIte, Pi.add_apply, Pi.single_eq_same, shiftStack_apply]
    rw [Nat.add_comm 1 (u (leftSite hab)), Finset.sum_range_succ', Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm 1 i]
  · have hne : v.1 ≠ a := fun h ↦ hv (Subtype.ext h)
    have hsing : (Pi.single (M := fun _ ↦ ℕ) v 1) (leftSite hab) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hv) 1
    simp only [hne, ↓reduceIte, zero_add, Pi.add_apply, hsing, shiftStack_apply]

/-- Splitting off the initial toppling at `v` from `rightExits`. -/
theorem rightExits_single_add {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (v : IntervalSite a b) (u : Odom a b) :
    rightExits hab ω (Pi.single v 1 + u) =
      (if v.1 = b then (ω (v, 0)).deltaR else 0) +
        rightExits hab (shiftStack (Pi.single v 1) ω) u := by
  rw [rightExits_def, rightExits_def]
  by_cases hv : v = rightSite hab
  · subst hv
    simp only [rightSite_val, ↓reduceIte, Pi.add_apply, Pi.single_eq_same, shiftStack_apply]
    rw [Nat.add_comm 1 (u (rightSite hab)), Finset.sum_range_succ', Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm 1 i]
  · have hne : v.1 ≠ b := fun h ↦ hv (Subtype.ext h)
    have hsing : (Pi.single (M := fun _ ↦ ℕ) v 1) (rightSite hab) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hv) 1
    simp only [hne, ↓reduceIte, zero_add, Pi.add_apply, hsing, shiftStack_apply]

/-- Pathwise first-toppling factorization: executing an initial toppling at an unstable vertex `v`
leaves the stabilized configuration unchanged, shifts the odometer by `Pi.single v 1`, and splits
the left and right boundary exits into the initial step plus the shifted-stack exits. -/
theorem stabilizeState_eq_of_first_topple {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η₀ : Config a b) (v : IntervalSite a b) (hv : IsUnstableAt η₀ v)
    (hstab : IsStable (stabilizeConfig a b (η₀ + (ω (v, 0)).vec a b v)
      (shiftStack (Pi.single v 1) ω))) :
    let η₁ := η₀ + (ω (v, 0)).vec a b v
    let ω₁ := shiftStack (Pi.single v 1) ω
    stabilizeConfig a b η₀ ω = stabilizeConfig a b η₁ ω₁ ∧
    stabilizeOdom a b η₀ ω = Pi.single v 1 + stabilizeOdom a b η₁ ω₁ ∧
    leftExits hab ω (stabilizeOdom a b η₀ ω) =
      (if v.1 = a then (ω (v, 0)).deltaL else 0) +
        leftExits hab ω₁ (stabilizeOdom a b η₁ ω₁) ∧
    rightExits hab ω (stabilizeOdom a b η₀ ω) =
      (if v.1 = b then (ω (v, 0)).deltaR else 0) +
        rightExits hab ω₁ (stabilizeOdom a b η₁ ω₁) := by
  dsimp only
  set η₁ : Config a b := η₀ + (ω (v, 0)).vec a b v
  set ω₁ : StackSpace a b := shiftStack (Pi.single v 1) ω
  have hstab' : IsStable (stabilizeState a b η₁ ω₁).1 := by
    rwa [← stabilizeConfig_def]
  obtain ⟨N, _, hdet⟩ := exists_detRun_eq_stabilizeState_of_isStable hstab'
  obtain ⟨β, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun a b ω₁ η₁ N
  have hβ_eq : runFrom a b ω₁ (η₁, 0) β = stabilizeState a b η₁ ω₁ := heqβ.symm.trans hdet
  have hstep : toppleOne a b ω (η₀, 0) v = (η₁, Pi.single v 1) := by
    rw [toppleOne_def]
    simp [η₁]
  have hword_run : runFrom a b ω (η₀, 0) (v :: β) =
      (stabilizeConfig a b η₁ ω₁, Pi.single v 1 + stabilizeOdom a b η₁ ω₁) := by
    rw [runFrom_cons, hstep, runFrom_shiftStack_eq, hβ_eq, stabilizeConfig_def, stabilizeOdom_def]
  have hword_leg : IsLegalFrom a b ω (η₀, 0) (v :: β) := by
    rw [isLegalFrom_cons, hstep, isLegalFrom_shiftStack_iff]
    exact ⟨hv, hlegβ⟩
  have hword_stab : IsStabilizingFrom a b ω (η₀, 0) (v :: β) := by
    refine ⟨hword_leg, ?_⟩
    rw [hword_run]
    exact hstab
  have htot := stabilizeState_eq_runFrom_of_isStabilizingFrom hword_stab
  rw [hword_run] at htot
  have hcfg : stabilizeConfig a b η₀ ω = stabilizeConfig a b η₁ ω₁ := by
    rw [stabilizeConfig_def, htot]
  have hodom : stabilizeOdom a b η₀ ω = Pi.single v 1 + stabilizeOdom a b η₁ ω₁ := by
    rw [stabilizeOdom_def, htot]
  refine ⟨hcfg, hodom, ?_, ?_⟩
  · rw [hodom]
    exact leftExits_single_add hab ω v (stabilizeOdom a b η₁ ω₁)
  · rw [hodom]
    exact rightExits_single_add hab ω v (stabilizeOdom a b η₁ ω₁)

/-- Distributional first-toppling factorization: the initial toppling instruction `ω (v, 0)` at
site `v` is uniform on `TopplingDir` and independent of the shifted stack
`shiftStack (Pi.single v 1) ω`. -/
theorem stackMeasure_first_topple_inter (a b : ℤ) (v : IntervalSite a b) (d : TopplingDir)
    {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    stackMeasure a b {ω | ω (v, 0) = d ∧ shiftStack (Pi.single v 1) ω ∈ F} =
      (1 / 3 : ℝ≥0∞) * stackMeasure a b F := by
  set u : Odom a b := Pi.single v 1
  set S : Set (IntervalSite a b × ℕ) := {p | p.2 < u p.1}
  have hv0 : (v, 0) ∈ S := by
    change 0 < (Pi.single (M := fun _ ↦ ℕ) v 1) v
    simp
  have hindep : IndepFun (fun ω : StackSpace a b ↦ ω (v, 0)) (shiftStack u) (stackMeasure a b) :=
    (indepFun_domRestrict_shiftStack a b u).comp
      (measurable_pi_apply (⟨(v, 0), hv0⟩ : S)) measurable_id
  have hset : {ω : StackSpace a b | ω (v, 0) = d ∧ shiftStack u ω ∈ F} =
      (fun ω : StackSpace a b ↦ ω (v, 0)) ⁻¹' {d} ∩ (shiftStack u) ⁻¹' F := by
    ext ω; simp
  rw [hset, hindep.measure_inter_preimage_eq_mul {d} F (measurableSet_singleton d) hF]
  have heval : (stackMeasure a b).map (fun ω : StackSpace a b ↦ ω (v, 0)) = topplingDirMeasure :=
    Measure.infinitePi_map_eval _ (v, 0)
  have h1 : stackMeasure a b ((fun ω : StackSpace a b ↦ ω (v, 0)) ⁻¹' {d}) = 1 / 3 := by
    rw [← Measure.map_apply (measurable_pi_apply (v, 0)) (measurableSet_singleton d), heval,
      topplingDirMeasure_singleton]
  have h2 : stackMeasure a b ((shiftStack u) ⁻¹' F) = stackMeasure a b F := by
    rw [← Measure.map_apply (measurable_shiftStack u) hF, map_shiftStack]
  rw [h1, h2]

/-- Real-valued form of `stackMeasure_first_topple_inter`. -/
theorem stackMeasure_real_first_topple_inter (a b : ℤ) (v : IntervalSite a b) (d : TopplingDir)
    {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    (stackMeasure a b).real {ω | ω (v, 0) = d ∧ shiftStack (Pi.single v 1) ω ∈ F} =
      (1 / 3 : ℝ) * (stackMeasure a b).real F := by
  rw [Measure.real, Measure.real, stackMeasure_first_topple_inter a b v d hF, ENNReal.toReal_mul]
  congr 1
  norm_num

end FirstToppling

/-! ### 2. Spatial Reflection Invariance -/

section ReflectionInvariance

namespace TopplingDir

/-- Spatial reflection of a toppling direction, swapping `left` and `right` and fixing `both`. -/
def flip : TopplingDir → TopplingDir
  | .left => .right
  | .right => .left
  | .both => .both

@[simp] theorem flip_left : flip .left = .right := by rfl
@[simp] theorem flip_right : flip .right = .left := by rfl
@[simp] theorem flip_both : flip .both = .both := by rfl

@[simp] theorem flip_flip (d : TopplingDir) : d.flip.flip = d := by
  cases d <;> rfl

@[simp] theorem deltaL_flip (d : TopplingDir) : d.flip.deltaL = d.deltaR := by
  cases d <;> rfl

@[simp] theorem deltaR_flip (d : TopplingDir) : d.flip.deltaR = d.deltaL := by
  cases d <;> rfl

/-- `TopplingDir.flip` is an involution. -/
theorem flip_involutive : Function.Involutive flip := flip_flip

/-- `TopplingDir.flip` is bijective. -/
theorem flip_bijective : Function.Bijective flip := flip_involutive.bijective

/-- `TopplingDir.flip` is injective. -/
theorem flip_injective : Function.Injective flip := flip_involutive.injective

end TopplingDir

/-- The uniform toppling direction measure is invariant under `TopplingDir.flip`. -/
theorem map_flip_topplingDirMeasure :
    topplingDirMeasure.map TopplingDir.flip = topplingDirMeasure := by
  refine Measure.ext_of_singleton fun d ↦ ?_
  have hpre : TopplingDir.flip ⁻¹' ({d} : Set TopplingDir) = {d.flip} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, TopplingDir.flip_flip], fun h ↦ by rw [h, TopplingDir.flip_flip]⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d), hpre,
    topplingDirMeasure_singleton, topplingDirMeasure_singleton]

/-- Reflection involution on `IntervalSite a b` sending `v ↦ a + b - v`. -/
def reflectSite (a b : ℤ) : IntervalSite a b ≃ IntervalSite a b where
  toFun v := ⟨a + b - v.1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp v.2; omega,
    by have := Finset.mem_Icc.mp v.2; omega⟩⟩
  invFun v := ⟨a + b - v.1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp v.2; omega,
    by have := Finset.mem_Icc.mp v.2; omega⟩⟩
  left_inv v := by ext; dsimp; omega
  right_inv v := by ext; dsimp; omega

@[simp] theorem reflectSite_apply_val (a b : ℤ) (v : IntervalSite a b) :
    (reflectSite a b v).1 = a + b - v.1 := by rfl

@[simp] theorem reflectSite_symm (a b : ℤ) :
    (reflectSite a b).symm = reflectSite a b := by rfl

@[simp] theorem reflectSite_reflectSite (a b : ℤ) (v : IntervalSite a b) :
    reflectSite a b (reflectSite a b v) = v :=
  (reflectSite a b).left_inv v

/-- `reflectSite a b` is an involution. -/
theorem reflectSite_involutive (a b : ℤ) : Function.Involutive (reflectSite a b) :=
  reflectSite_reflectSite a b

@[simp] theorem reflectSite_leftSite {a b : ℤ} (hab : a ≤ b) :
    reflectSite a b (leftSite hab) = rightSite hab := by
  ext
  simp [reflectSite_apply_val]

@[simp] theorem reflectSite_rightSite {a b : ℤ} (hab : a ≤ b) :
    reflectSite a b (rightSite hab) = leftSite hab := by
  ext
  simp [reflectSite_apply_val]

/-- Reflection equivariance of Dirac delta configurations. -/
theorem deltaConfig_comp_reflectSite (a b : ℤ) (i : ℤ) (w : IntervalSite a b) :
    deltaConfig a b i (reflectSite a b w) = deltaConfig a b (a + b - i) w := by
  simp only [deltaConfig_apply, reflectSite_apply_val]
  congr 1
  exact propext ⟨by omega, by omega⟩

/-- The full configuration is invariant under `reflectSite`. -/
theorem fullConfig_comp_reflectSite (a b : ℤ) :
    fullConfig a b ∘ reflectSite a b = fullConfig a b := by
  funext w
  simp

/-- Reflection equivariance of toppling increment vectors. -/
theorem TopplingDir.vec_flip_reflectSite (a b : ℤ) (v w : IntervalSite a b) (d : TopplingDir) :
    (d.flip).vec a b (reflectSite a b v) (reflectSite a b w) = d.vec a b v w := by
  cases d <;>
    simp only [TopplingDir.flip_left, TopplingDir.flip_right, TopplingDir.flip_both,
      TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
      Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply, reflectSite_apply_val] <;>
    split_ifs <;> omega

/-- Reflect an instruction stack spatially via `reflectSite a b` and flip every direction. -/
def reflectStack (a b : ℤ) (ω : StackSpace a b) : StackSpace a b :=
  fun p ↦ (ω (reflectSite a b p.1, p.2)).flip

theorem reflectStack_def (a b : ℤ) (ω : StackSpace a b) :
    reflectStack a b ω = fun p ↦ (ω (reflectSite a b p.1, p.2)).flip := by rfl

@[simp] theorem reflectStack_apply (a b : ℤ) (ω : StackSpace a b) (p : IntervalSite a b × ℕ) :
    reflectStack a b ω p = (ω (reflectSite a b p.1, p.2)).flip := by rfl

@[simp] theorem reflectStack_reflectStack (a b : ℤ) (ω : StackSpace a b) :
    reflectStack a b (reflectStack a b ω) = ω := by
  funext p
  simp [reflectStack_apply]

/-- `reflectStack a b` is measurable. -/
theorem measurable_reflectStack (a b : ℤ) : Measurable (reflectStack a b) :=
  Measurable.of_eval fun p ↦
    (measurable_of_countable TopplingDir.flip).comp
      (measurable_pi_apply (reflectSite a b p.1, p.2))

private theorem map_infinitePi_precomp_flip {ι' ι : Type*} {f : ι' → ι}
    (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : ι ↦ topplingDirMeasure)).map (fun ω j ↦ (ω (f j)).flip) =
      Measure.infinitePi (fun _ : ι' ↦ topplingDirMeasure) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hmeas : Measurable (fun ω : ι → TopplingDir ↦ fun j : ι' ↦ (ω (f j)).flip) :=
    Measurable.of_eval fun j ↦
      (measurable_of_countable TopplingDir.flip).comp (measurable_pi_apply (f j))
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ ↦ ht j)]
  have hpre : ((fun ω : ι → TopplingDir ↦ fun j : ι' ↦ (ω (f j)).flip) ⁻¹' (s : Set ι').pi t) =
      ((s.image f : Finset ι) : Set ι).pi
        (fun i ↦
          if hi : ∃ j ∈ s, f j = i then TopplingDir.flip ⁻¹' t hi.choose else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h i ⟨j, hj, rfl⟩
      have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
      simp only [hex, ↓reduceDIte, Set.mem_preimage]
      have heq : hex.choose = j := hf hex.choose_spec.2
      rw [heq]
      exact h j hj
    · intro h j hj
      have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
      have h1 := h (f j) ⟨j, hj, rfl⟩
      simp only [hex, ↓reduceDIte, Set.mem_preimage] at h1
      have heq : hex.choose = j := hf hex.choose_spec.2
      rwa [heq] at h1
  rw [hpre, Measure.infinitePi_pi _ (fun i _ ↦ ?_), Finset.prod_image (fun _ _ _ _ h ↦ hf h)]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
    have heq : hex.choose = j := hf hex.choose_spec.2
    simp only [hex, ↓reduceDIte, heq]
    rw [← Measure.map_apply (measurable_of_countable TopplingDir.flip) (ht j),
      map_flip_topplingDirMeasure]
  · split_ifs with hex
    · exact (measurable_of_countable TopplingDir.flip) (ht hex.choose)
    · exact MeasurableSet.univ

/-- `reflectStack a b` preserves `stackMeasure a b`. -/
theorem map_reflectStack (a b : ℤ) :
    (stackMeasure a b).map (reflectStack a b) = stackMeasure a b :=
  map_infinitePi_precomp_flip (fun _ _ h ↦
    Prod.ext ((reflectSite a b).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)

private theorem toppleOne_reflect (a b : ℤ) (ω : StackSpace a b) (η : Config a b) (u : Odom a b)
    (v : IntervalSite a b) :
    toppleOne a b (reflectStack a b ω) (η ∘ reflectSite a b, u ∘ reflectSite a b)
        (reflectSite a b v) =
      ((toppleOne a b ω (η, u) v).1 ∘ reflectSite a b,
        (toppleOne a b ω (η, u) v).2 ∘ reflectSite a b) := by
  ext w
  · simp only [toppleOne_fst, reflectStack_apply, Function.comp_apply, Pi.add_apply,
      reflectSite_reflectSite]
    conv_lhs =>
      arg 2
      rw [← reflectSite_reflectSite a b w, TopplingDir.vec_flip_reflectSite]
  · simp only [toppleOne_snd, Function.comp_apply, Pi.add_apply]
    by_cases hw : reflectSite a b w = v
    · have hw' : w = reflectSite a b v := by
        rw [← hw, reflectSite_reflectSite]
      simp [hw']
    · have hw' : w ≠ reflectSite a b v := fun h ↦
        hw (by rw [h, reflectSite_reflectSite])
      rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw']

/-- `runFrom` commutes with spatial reflection. -/
theorem runFrom_reflect (a b : ℤ) (ω : StackSpace a b) (η : Config a b)
    (α : List (IntervalSite a b)) :
    runFrom a b (reflectStack a b ω) (η ∘ reflectSite a b, 0) (α.map (reflectSite a b)) =
      ((runFrom a b ω (η, 0) α).1 ∘ reflectSite a b,
        (runFrom a b ω (η, 0) α).2 ∘ reflectSite a b) := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α v ih =>
    rw [List.map_append, List.map_singleton, runFrom_append, ih, runFrom_append]
    exact toppleOne_reflect a b ω _ _ v

/-- `IsLegalFrom` is invariant under spatial reflection. -/
theorem isLegalFrom_reflect (a b : ℤ) (ω : StackSpace a b) (η : Config a b)
    (α : List (IntervalSite a b)) :
    IsLegalFrom a b (reflectStack a b ω) (η ∘ reflectSite a b, 0) (α.map (reflectSite a b)) ↔
      IsLegalFrom a b ω (η, 0) α := by
  induction α using List.reverseRecOn with
  | nil => simp [isLegalFrom_nil]
  | append_singleton α v ih =>
    rw [List.map_append, List.map_singleton, isLegalFrom_append, isLegalFrom_append, ih,
      runFrom_reflect]
    simp [isLegalFrom_cons, isLegalFrom_nil, isUnstableAt_def]

/-- `IsStable` is invariant under spatial reflection. -/
theorem isStable_comp_reflectSite (a b : ℤ) (η : Config a b) :
    IsStable (η ∘ reflectSite a b) ↔ IsStable η := by
  rw [isStable_def, isStable_def]
  constructor
  · intro h v
    simpa using h (reflectSite a b v)
  · intro h w
    exact h (reflectSite a b w)

/-- `stabilizeState` commutes with spatial reflection. -/
theorem stabilizeState_reflect (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b)
    (hstab : IsStable (stabilizeConfig a b η₀ ω)) :
    stabilizeState a b (η₀ ∘ reflectSite a b) (reflectStack a b ω) =
      ((stabilizeConfig a b η₀ ω) ∘ reflectSite a b,
        (stabilizeOdom a b η₀ ω) ∘ reflectSite a b) := by
  have hstab' : IsStable (stabilizeState a b η₀ ω).1 := by
    rwa [← stabilizeConfig_def]
  obtain ⟨N, _, hdet'⟩ := exists_detRun_eq_stabilizeState_of_isStable hstab'
  have hdet : detRun a b ω η₀ N = (stabilizeConfig a b η₀ ω, stabilizeOdom a b η₀ ω) := by
    rw [hdet', stabilizeConfig_def, stabilizeOdom_def]
  obtain ⟨α, hlegα, heqα⟩ := exists_isLegalFrom_detRun a b ω η₀ N
  have hα_stab : IsStabilizingFrom a b ω (η₀, 0) α := ⟨hlegα, heqα ▸ hdet ▸ hstab⟩
  have hα_refl : IsStabilizingFrom a b (reflectStack a b ω)
      (η₀ ∘ reflectSite a b, 0) (α.map (reflectSite a b)) := by
    refine ⟨(isLegalFrom_reflect a b ω η₀ α).mpr hlegα, ?_⟩
    rw [runFrom_reflect, isStable_comp_reflectSite]
    exact hα_stab.2
  rw [stabilizeState_eq_runFrom_of_isStabilizingFrom hα_refl, runFrom_reflect,
    heqα.symm.trans hdet]

/-- `stabilizeConfig` commutes with spatial reflection. -/
theorem stabilizeConfig_reflect (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b)
    (hstab : IsStable (stabilizeConfig a b η₀ ω)) :
    stabilizeConfig a b (η₀ ∘ reflectSite a b) (reflectStack a b ω) =
      (stabilizeConfig a b η₀ ω) ∘ reflectSite a b := by
  rw [stabilizeConfig_def, stabilizeState_reflect a b ω η₀ hstab]

/-- `stabilizeOdom` commutes with spatial reflection. -/
theorem stabilizeOdom_reflect (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b)
    (hstab : IsStable (stabilizeConfig a b η₀ ω)) :
    stabilizeOdom a b (η₀ ∘ reflectSite a b) (reflectStack a b ω) =
      (stabilizeOdom a b η₀ ω) ∘ reflectSite a b := by
  rw [stabilizeOdom_def, stabilizeState_reflect a b ω η₀ hstab]

/-- Spatial reflection swaps `leftExits` and `rightExits`. -/
theorem exits_reflect {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b) :
    leftExits hab (reflectStack a b ω) (u ∘ reflectSite a b) = rightExits hab ω u ∧
    rightExits hab (reflectStack a b ω) (u ∘ reflectSite a b) = leftExits hab ω u := by
  refine ⟨?_, ?_⟩
  · rw [leftExits_def, rightExits_def]
    simp only [Function.comp_apply, reflectSite_leftSite, reflectStack_apply,
      TopplingDir.deltaL_flip]
  · rw [rightExits_def, leftExits_def]
    simp only [Function.comp_apply, reflectSite_rightSite, reflectStack_apply,
      TopplingDir.deltaR_flip]

end ReflectionInvariance

end Papers.arxiv_2603_16304
