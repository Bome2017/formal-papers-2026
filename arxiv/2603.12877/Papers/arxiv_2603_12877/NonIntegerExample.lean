module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Niels Langeveld, "Coincidence
   of invariant measure for the alternate base transformations", arXiv:2603.12877,
   https://arxiv.org/abs/2603.12877v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12877.MainCharacterization
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Equal Discontinuity Orbits With Distinct Measures and Refutation of Conjecture 1

Formalization of Section 4, Example 1 and Conjecture 1 of
`arXiv:2603.12877v1`:
- **Example 1**: $T_{\frac{3}{2}\circ\frac{4}{3}}$ and $T_{\frac{9}{2}\circ\frac{4}{3}}$ share
  the same discontinuity orbits $\{1/2, 0\}$ from $1$ and $\{0\}$ from $1/2$, yet their unique
  ACIPs have distinct densities $\frac{2}{3}(1 + \mathbf{1}_{[0, 1/2)})$ and
  $\frac{6}{7}(1 + \frac{1}{3}\mathbf{1}_{[0, 1/2)})$, so
  $\mu_{(4/3, 3/2)} \ne \mu_{(4/3, 9/2)}$ and $\mu_{(3/2, 4/3)} \ne \mu_{(9/2, 4/3)}$.
- **Conjecture 1 and its refutation**: `AlternateBaseCoincidenceConjecture` formalizes
  Conjecture 1 (`coincidence_of_invariant_measures.tex`, lines 658–660), and
  `not_alternateBaseCoincidenceConjecture` refutes it unconditionally under standard Lean axioms
  via $\varphi = (1 + \sqrt{5})/2$ and $\psi = (3 + \sqrt{5})/2$ ($\mu_\varphi = \mu_\psi$).

## Main declarations

- `Papers.arxiv_2603_12877.exampleDensityOne`,
  `Papers.arxiv_2603_12877.exampleDensityTwo`,
  `Papers.arxiv_2603_12877.example_same_discontinuity_orbits`,
  `Papers.arxiv_2603_12877.betaCompMeasure_three_half_four_thirds`,
  `Papers.arxiv_2603_12877.betaCompMeasure_nine_half_four_thirds`,
  `Papers.arxiv_2603_12877.example_nonequal_measures` (Example 1).
- `Papers.arxiv_2603_12877.AlternateBaseCoincidenceConjecture`,
  `Papers.arxiv_2603_12877.AlternateBaseCoincidenceConjecture_def`,
  `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_eq_of_parryMeasure_eq`,
  `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_goldenRatio_eq`,
  `Papers.arxiv_2603_12877.not_alternateBaseCoincidenceConjecture`
  (Conjecture 1 and its refutation).

## Source correspondence

- `coincidence_of_invariant_measures.tex` (`arXiv:2603.12877v1`):
  - Section 4, Example 1: `exampleDensityOne`,
    `exampleDensityTwo`, `example_same_discontinuity_orbits`,
    `betaCompMeasure_three_half_four_thirds`, `betaCompMeasure_nine_half_four_thirds`,
    `example_nonequal_measures`.
  - Section 4, Conjecture 1 (lines 658–660): `AlternateBaseCoincidenceConjecture`,
    `not_alternateBaseCoincidenceConjecture`.

## Formalization notes

- Conjecture 1 in `arXiv:2603.12877v1` (lines 658–660) overlooks equal-Parry pairs
  $(\alpha, \alpha)$ and $(\beta, \beta)$ with $\mu_\alpha = \mu_\beta$;
  `not_alternateBaseCoincidenceConjecture` refutes it unconditionally via $\varphi = (1+\sqrt{5})/2$
  and $\psi = (3+\sqrt{5})/2$.
-/

@[expose] public section

namespace Papers.arxiv_2603_12877

open Dynamics Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Explicit Counterexample With Equal Discontinuity Orbits (Example 1) -/

/-- Invariant probability density $f_{\frac{3}{2}\circ\frac{4}{3}}(x) =
\frac{2}{3}(1 + \mathbf{1}_{[0, 1/2)}(x))$ on $[0, 1)$ from Example 1. -/
noncomputable def exampleDensityOne (x : ℝ) : ℝ :=
  (2 / 3) * (1 + if x < 1 / 2 then 1 else 0)

/-- Invariant probability density $f_{\frac{9}{2}\circ\frac{4}{3}}(x) =
\frac{6}{7}(1 + \frac{1}{3}\mathbf{1}_{[0, 1/2)}(x))$ on $[0, 1)$ from Example 1. -/
noncomputable def exampleDensityTwo (x : ℝ) : ℝ :=
  (6 / 7) * (1 + (1 / 3) * (if x < 1 / 2 then 1 else 0))

private lemma betaComp_three_half_four_thirds_branches {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3) x =
      if x < 1 / 2 then 2 * x else if x < 3 / 4 then 2 * x - 1 else 2 * x - 3 / 2 := by
  rw [betaComp_apply, betaMap_apply, betaMap_apply, Int.fract, Int.fract]
  have fl_eq : ∀ {y : ℝ} (n : ℤ), (n : ℝ) ≤ y → y < (n : ℝ) + 1 → ⌊y⌋ = n := fun _ h1 h2 ↦
    Int.floor_eq_iff.mpr ⟨h1, h2⟩
  split_ifs with h1 h2
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 0 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 1 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 1 (by linarith) (by linarith), Int.cast_one,
      fl_eq 0 (by linarith) (by linarith)]
    norm_num; ring

private lemma betaComp_nine_half_four_thirds_branches {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3) x =
      if x < 1 / 6 then 6 * x
      else if x < 2 / 6 then 6 * x - 1
      else if x < 3 / 6 then 6 * x - 2
      else if x < 4 / 6 then 6 * x - 3
      else if x < 3 / 4 then 6 * x - 4
      else if x < 11 / 12 then 6 * x - 9 / 2
      else 6 * x - 11 / 2 := by
  rw [betaComp_apply, betaMap_apply, betaMap_apply, Int.fract, Int.fract]
  have fl_eq : ∀ {y : ℝ} (n : ℤ), (n : ℝ) ≤ y → y < (n : ℝ) + 1 → ⌊y⌋ = n := fun _ h1 h2 ↦
    Int.floor_eq_iff.mpr ⟨h1, h2⟩
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 0 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 1 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 2 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 3 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 0 (by linarith) (by linarith), Int.cast_zero, sub_zero,
      fl_eq 4 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 1 (by linarith) (by linarith), Int.cast_one,
      fl_eq 0 (by linarith) (by linarith)]
    norm_num; ring
  · rw [fl_eq 1 (by linarith) (by linarith), Int.cast_one,
      fl_eq 1 (by linarith) (by linarith)]
    norm_num; ring

private lemma lintegral_preimage_affine_Ico {a b : ℝ} (ha : 0 < a) {l u : ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ _ in ((fun x ↦ a * x - b) ⁻¹' B) ∩ Ico l u, (1 : ℝ≥0∞) ∂volume) =
      ENNReal.ofReal a⁻¹ * volume (B ∩ Ico (a * l - b) (a * u - b)) := by
  let φ : ℝ → ℝ := fun z ↦ (z + b) / a
  have hpre : φ ⁻¹' (((fun x ↦ a * x - b) ⁻¹' B) ∩ Ico l u) =
      B ∩ Ico (a * l - b) (a * u - b) := by
    ext z; simp only [mem_preimage, mem_inter_iff, mem_Ico, φ]
    have harg : a * ((z + b) / a) - b = z := by field_simp [ha.ne']; ring
    refine ⟨fun ⟨hzB, hzl, hzu⟩ ↦ ?_, fun ⟨hzB, hzl, hzu⟩ ↦ ?_⟩
    · refine ⟨by rwa [harg] at hzB, ?_, ?_⟩
      · have := (le_div_iff₀ ha).mp hzl; linarith [mul_comm l a]
      · have := (div_lt_iff₀ ha).mp hzu; linarith [mul_comm u a]
    · refine ⟨by rwa [harg], ?_, ?_⟩
      · exact (le_div_iff₀ ha).mpr (by linarith [mul_comm l a])
      · exact (div_lt_iff₀ ha).mpr (by linarith [mul_comm u a])
  have hmeas_set : MeasurableSet (((fun x ↦ a * x - b) ⁻¹' B) ∩ Ico l u) :=
    (hB.preimage ((measurable_const_mul a).sub measurable_const)).inter measurableSet_Ico
  have hm1 : Measurable (fun w : ℝ ↦ a⁻¹ * w) := measurable_const_mul a⁻¹
  have hm2 : Measurable (fun z : ℝ ↦ z + b) := measurable_id.add_const b
  have hcomp : φ = (fun w : ℝ ↦ a⁻¹ * w) ∘ (fun z : ℝ ↦ z + b) := by
    ext z; dsimp only [φ, Function.comp_apply]; rw [div_eq_inv_mul]
  have hmeas_φ : Measurable φ := by dsimp only [φ]; fun_prop
  have hvol : volume (B ∩ Ico (a * l - b) (a * u - b)) =
      ENNReal.ofReal a * volume (((fun x ↦ a * x - b) ⁻¹' B) ∩ Ico l u) := by
    rw [← hpre, ← Measure.map_apply hmeas_φ hmeas_set,
      hcomp, ← Measure.map_map hm1 hm2,
      (measurePreserving_add_right volume b).map_eq,
      Real.map_volume_mul_left (inv_ne_zero ha.ne'),
      smul_apply, smul_eq_mul, inv_inv, abs_of_pos ha]
  rw [setLIntegral_one, hvol, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_piece_Ico {T f : ℝ → ℝ} {a b c l u : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hT_meas : Measurable T) {B : Set ℝ} (hB : MeasurableSet B)
    (hT_eq : EqOn T (fun x ↦ a * x - b) (Ico l u))
    (hf_eq : EqOn f (fun _ ↦ c) (Ico l u)) :
    (∫⁻ y in (T ⁻¹' B) ∩ Ico l u, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (c * a⁻¹) * volume (B ∩ Ico (a * l - b) (a * u - b)) := by
  have hset : (T ⁻¹' B) ∩ Ico l u = ((fun x ↦ a * x - b) ⁻¹' B) ∩ Ico l u := by
    ext y; simp only [mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    · have hTeq : T y = a * y - b := hT_eq h2
      rwa [← hTeq]
    · have hTeq : T y = a * y - b := hT_eq h2
      rwa [hTeq]
  have hcongr : EqOn (fun y ↦ ENNReal.ofReal (f y)) (fun _ ↦ ENNReal.ofReal c)
      ((T ⁻¹' B) ∩ Ico l u) := fun y hy ↦ by dsimp only; rw [hf_eq hy.2]
  rw [setLIntegral_congr_fun ((hB.preimage hT_meas).inter measurableSet_Ico) hcongr,
    setLIntegral_const, ← setLIntegral_one, hset, lintegral_preimage_affine_Ico ha hB,
    ← mul_assoc, ← ENNReal.ofReal_mul hc]

private lemma orbit_succ_eq_of_zero_half {T : ℝ → ℝ}
    (h0 : T 0 = 0) (hh : T (1 / 2) = 0) (h1 : T 1 = 1 / 2) :
    Set.range (fun n : ℕ ↦ T^[n + 1] 1) = ({0, 1 / 2} : Set ℝ) ∧
      Set.range (fun n : ℕ ↦ T^[n + 1] (1 / 2)) = ({0} : Set ℝ) := by
  have h0_it : ∀ n : ℕ, T^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h0]
  have hh_it : ∀ n : ℕ, T^[n + 1] (1 / 2) = 0 := fun n ↦ by
    rw [Function.iterate_succ_apply, hh, h0_it]
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inr (by simpa using h1)
      | succ k =>
        rw [Function.iterate_succ_apply, h1, hh_it k]
        exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by rw [Function.iterate_succ_apply, h1, hh_it 0]⟩
      · exact ⟨0, by simpa using h1⟩
  · simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ by rw [← hn, hh_it n], fun hy ↦ ⟨0, by rw [hy, hh_it 0]⟩⟩

/-- **Example 1 (`\label{ex:nonequalmeasures}`, equal discontinuity orbits)**:
for $T_1 = T_{\frac{3}{2}} \circ T_{\frac{4}{3}}$ and $T_2 = T_{\frac{9}{2}} \circ T_{\frac{4}{3}}$,
the outer discontinuities satisfy $T_{3/2}(1) = T_{9/2}(1) = 1/2$, while both compositions map
$1 \mapsto 1/2 \mapsto 0 \mapsto 0$ and hence share identical forward discontinuity orbits
$\{0, 1/2\}$ from $1$ and $\{0\}$ from $1/2$. -/
theorem example_same_discontinuity_orbits :
    let T₁ : ℝ → ℝ := betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3)
    let T₂ : ℝ → ℝ := betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3)
    betaMap ((3 : ℝ) / 2) 1 = 1 / 2 ∧
    betaMap ((9 : ℝ) / 2) 1 = 1 / 2 ∧
    T₁ 1 = 1 / 2 ∧ T₂ 1 = 1 / 2 ∧
    T₁ (1 / 2) = 0 ∧ T₂ (1 / 2) = 0 ∧
    Set.range (fun n : ℕ ↦ T₁^[n + 1] 1) = ({0, 1 / 2} : Set ℝ) ∧
    Set.range (fun n : ℕ ↦ T₂^[n + 1] 1) = ({0, 1 / 2} : Set ℝ) ∧
    Set.range (fun n : ℕ ↦ T₁^[n + 1] (1 / 2)) = ({0} : Set ℝ) ∧
    Set.range (fun n : ℕ ↦ T₂^[n + 1] (1 / 2)) = ({0} : Set ℝ) := by
  dsimp only
  set T₁ : ℝ → ℝ := betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3)
  set T₂ : ℝ → ℝ := betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3)
  have hb3 : betaMap ((3 : ℝ) / 2) 1 = 1 / 2 := by
    rw [betaMap_apply, Int.fract]
    have hf : ⌊(3 : ℝ) / 2 * 1⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  have hb9 : betaMap ((9 : ℝ) / 2) 1 = 1 / 2 := by
    rw [betaMap_apply, Int.fract]
    have hf : ⌊(9 : ℝ) / 2 * 1⌋ = 4 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  have hb4 : betaMap ((4 : ℝ) / 3) 1 = 1 / 3 := by
    rw [betaMap_apply, Int.fract]
    have hf : ⌊(4 : ℝ) / 3 * 1⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  have hT₁_1 : T₁ 1 = 1 / 2 := by
    dsimp only [T₁]
    rw [betaComp_apply, hb4, betaMap_apply, Int.fract]
    have hf : ⌊(3 : ℝ) / 2 * (1 / 3)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  have hT₂_1 : T₂ 1 = 1 / 2 := by
    dsimp only [T₂]
    rw [betaComp_apply, hb4, betaMap_apply, Int.fract]
    have hf : ⌊(9 : ℝ) / 2 * (1 / 3)⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  have hT₁_0 : T₁ 0 = 0 := by
    dsimp only [T₁]; rw [betaComp_apply, betaMap_zero, betaMap_zero]
  have hT₂_0 : T₂ 0 = 0 := by
    dsimp only [T₂]; rw [betaComp_apply, betaMap_zero, betaMap_zero]
  have hT₁_half : T₁ (1 / 2) = 0 := by
    dsimp only [T₁]
    rw [betaComp_three_half_four_thirds_branches (by norm_num) (by norm_num)]
    norm_num
  have hT₂_half : T₂ (1 / 2) = 0 := by
    dsimp only [T₂]
    rw [betaComp_nine_half_four_thirds_branches (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨hO1_1, hO1_h⟩ := orbit_succ_eq_of_zero_half hT₁_0 hT₁_half hT₁_1
  obtain ⟨hO2_1, hO2_h⟩ := orbit_succ_eq_of_zero_half hT₂_0 hT₂_half hT₂_1
  exact ⟨hb3, hb9, hT₁_1, hT₂_1, hT₁_half, hT₂_half, hO1_1, hO2_1, hO1_h, hO2_h⟩

/-- **Example 1 (`\label{ex:nonequalmeasures}`, first density)**:
the unique ACIP `betaCompMeasure (3 / 2) (4 / 3)` of $T_{\frac{3}{2}} \circ T_{\frac{4}{3}}$ has
density `exampleDensityOne` $= \frac{2}{3}(1 + \mathbf{1}_{[0, 1/2)})$ on $[0, 1)$. -/
theorem betaCompMeasure_three_half_four_thirds :
    betaCompMeasure ((3 : ℝ) / 2) ((4 : ℝ) / 3) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (exampleDensityOne x) := by
  set f : ℝ → ℝ := exampleDensityOne
  set μ : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
  set T : ℝ → ℝ := betaComp ((3 : ℝ) / 2) ((4 : ℝ) / 3)
  have hf_lt : ∀ {x : ℝ}, x < 1 / 2 → f x = 4 / 3 := fun hx ↦ by
    dsimp only [f, exampleDensityOne]; simp only [hx, ↓reduceIte]; norm_num
  have hf_ge : ∀ {x : ℝ}, 1 / 2 ≤ x → f x = 2 / 3 := fun hx ↦ by
    dsimp only [f, exampleDensityOne]; simp only [not_lt.mpr hx, ↓reduceIte]; norm_num
  have h_step_repr : ∀ x ∈ Ico (0 : ℝ) 1,
      ENNReal.ofReal (f x) =
        ENNReal.ofReal (2 / 3) +
          (Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ ENNReal.ofReal (2 / 3)) x := by
    intro x hx
    by_cases h1 : x < 1 / 2
    · rw [hf_lt h1, Set.indicator_of_mem (show x ∈ Ico (0 : ℝ) (1 / 2) from ⟨hx.1, h1⟩),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [hf_ge (not_lt.mp h1),
        Set.indicator_of_notMem (show x ∉ Ico (0 : ℝ) (1 / 2) from fun h ↦ h1 h.2), add_zero]
  have hint_B : ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ Ico (0 : ℝ) 1 →
      (∫⁻ x in B, ENNReal.ofReal (f x) ∂volume) =
        ENNReal.ofReal (2 / 3) * volume B +
          ENNReal.ofReal (2 / 3) * volume (B ∩ Ico (0 : ℝ) (1 / 2)) := by
    intro B hB hBI
    rw [setLIntegral_congr_fun hB (fun x hx ↦ h_step_repr x (hBI hx)),
      lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      setLIntegral_const, inter_comm (Ico 0 (1 / 2)) B]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hint_B measurableSet_Ico Subset.rfl,
      inter_eq_right.mpr (Ico_subset_Ico_right (by norm_num)),
      Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hμ_ac : μ ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hmp : MeasurePreserving T μ μ := by
    have hT_meas : Measurable T := measurable_betaComp _ _
    refine ⟨hT_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hT_meas hA]
    dsimp only [μ]
    rw [withDensity_apply _ (hA.preimage hT_meas),
      Measure.restrict_restrict (hA.preimage hT_meas),
      withDensity_apply _ hA, Measure.restrict_restrict hA]
    let B : Set ℝ := A ∩ Ico 0 1
    have hB : MeasurableSet B := hA.inter measurableSet_Ico
    have hsplit : Ico (0 : ℝ) 1 = (Ico 0 (1 / 2) ∪ Ico (1 / 2) (3 / 4)) ∪ Ico (3 / 4) 1 := by
      rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
        Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    have hpre_eq : (T ⁻¹' A) ∩ Ico 0 1 =
        (((T ⁻¹' B) ∩ Ico 0 (1 / 2)) ∪ ((T ⁻¹' B) ∩ Ico (1 / 2) (3 / 4))) ∪
          ((T ⁻¹' B) ∩ Ico (3 / 4) 1) := by
      have hB_pre : (T ⁻¹' A) ∩ Ico 0 1 = (T ⁻¹' B) ∩ Ico 0 1 := by
        ext y; simp only [mem_inter_iff, mem_preimage, B]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, betaComp_mem_Ico _ _ y⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hB_pre, hsplit, inter_union_distrib_left, inter_union_distrib_left]
    have hd1 : Disjoint ((T ⁻¹' B) ∩ Ico 0 (1 / 2)) ((T ⁻¹' B) ∩ Ico (1 / 2) (3 / 4)) :=
      (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]).mono inter_subset_right
        inter_subset_right
    have hd2 : Disjoint (((T ⁻¹' B) ∩ Ico 0 (1 / 2)) ∪ ((T ⁻¹' B) ∩ Ico (1 / 2) (3 / 4)))
        ((T ⁻¹' B) ∩ Ico (3 / 4) 1) :=
      Disjoint.union_left
        ((disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]).mono inter_subset_right
          inter_subset_right)
        ((disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]).mono inter_subset_right
          inter_subset_right)
    have hm_piece : ∀ {l u : ℝ}, MeasurableSet ((T ⁻¹' B) ∩ Ico l u) := fun {_ _} ↦
      (hB.preimage hT_meas).inter measurableSet_Ico
    rw [hpre_eq, lintegral_union hm_piece hd2, lintegral_union hm_piece hd1]
    have h0 : (∫⁻ y in (T ⁻¹' B) ∩ Ico 0 (1 / 2), ENNReal.ofReal (f y) ∂volume) =
        ENNReal.ofReal (4 / 3 * (2 : ℝ)⁻¹) * volume (B ∩ Ico (2 * 0 - 0) (2 * (1 / 2) - 0)) :=
      lintegral_piece_Ico (by norm_num) (by norm_num) hT_meas hB
        (fun x hx ↦ by
          dsimp only [T]
          rw [betaComp_three_half_four_thirds_branches hx.1 (hx.2.trans (by norm_num))]
          simp only [hx.2, ↓reduceIte]; ring)
        (fun _ hx ↦ hf_lt hx.2)
    have h1 : (∫⁻ y in (T ⁻¹' B) ∩ Ico (1 / 2) (3 / 4), ENNReal.ofReal (f y) ∂volume) =
        ENNReal.ofReal (2 / 3 * (2 : ℝ)⁻¹) *
          volume (B ∩ Ico (2 * (1 / 2) - 1) (2 * (3 / 4) - 1)) :=
      lintegral_piece_Ico (by norm_num) (by norm_num) hT_meas hB
        (fun x hx ↦ by
          dsimp only [T]
          rw [betaComp_three_half_four_thirds_branches (by linarith [hx.1])
            (hx.2.trans (by norm_num))]
          simp only [not_lt.mpr hx.1, hx.2, ↓reduceIte])
        (fun _ hx ↦ hf_ge hx.1)
    have h2 : (∫⁻ y in (T ⁻¹' B) ∩ Ico (3 / 4) 1, ENNReal.ofReal (f y) ∂volume) =
        ENNReal.ofReal (2 / 3 * (2 : ℝ)⁻¹) *
          volume (B ∩ Ico (2 * (3 / 4) - 3 / 2) (2 * 1 - 3 / 2)) :=
      lintegral_piece_Ico (by norm_num) (by norm_num) hT_meas hB
        (fun x hx ↦ by
          dsimp only [T]
          rw [betaComp_three_half_four_thirds_branches (by linarith [hx.1]) hx.2]
          simp only [not_lt.mpr (by linarith [hx.1] : (1 / 2 : ℝ) ≤ x),
            not_lt.mpr hx.1, ↓reduceIte])
        (fun _ hx ↦ hf_ge (by linarith [hx.1]))
    rw [h0, h1, h2, hint_B hB inter_subset_right]
    norm_num [B, inter_eq_left.mpr inter_subset_right]
    have hc : ENNReal.ofReal (1 / 3) * 2 = ENNReal.ofReal (2 / 3) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc ENNReal.ofReal (2 / 3) * volume (A ∩ Ico 0 1) +
          ENNReal.ofReal (1 / 3) * volume (A ∩ Ico 0 1 ∩ Ico 0 (1 / 2)) +
          ENNReal.ofReal (1 / 3) * volume (A ∩ Ico 0 1 ∩ Ico 0 (1 / 2))
        = ENNReal.ofReal (2 / 3) * volume (A ∩ Ico 0 1) +
          (ENNReal.ofReal (1 / 3) * 2) * volume (A ∩ Ico 0 1 ∩ Ico 0 (1 / 2)) := by ring
      _ = ENNReal.ofReal (2 / 3) * volume (A ∩ Ico 0 1) +
          ENNReal.ofReal (2 / 3) * volume (A ∩ Ico 0 1 ∩ Ico 0 (1 / 2)) := by rw [hc]
  exact ((eq_betaCompMeasure_iff (by norm_num : 1 < (3 : ℝ) / 2)
    (by norm_num : 1 < (4 : ℝ) / 3) (μ := μ)).mpr ⟨hμ_prob, hmp, hμ_ac⟩).symm

private lemma lintegral_nine_half_four_thirds_pieces {B : Set ℝ} (hB : MeasurableSet B)
    (hB_sub : B ⊆ Ico 0 1) :
    (∫⁻ y in (betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3) ⁻¹' B) ∩ Ico 0 1,
      ENNReal.ofReal (exampleDensityTwo y) ∂volume) =
      ENNReal.ofReal (6 / 7) * volume B +
        ENNReal.ofReal (2 / 7) * volume (B ∩ Ico (0 : ℝ) (1 / 2)) := by
  set f : ℝ → ℝ := exampleDensityTwo
  set T : ℝ → ℝ := betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3)
  have hf_lt : ∀ {x : ℝ}, x < 1 / 2 → f x = 8 / 7 := fun hx ↦ by
    dsimp only [f, exampleDensityTwo]; simp only [hx, ↓reduceIte]; norm_num
  have hf_ge : ∀ {x : ℝ}, 1 / 2 ≤ x → f x = 6 / 7 := fun hx ↦ by
    dsimp only [f, exampleDensityTwo]; simp only [not_lt.mpr hx, ↓reduceIte]; norm_num
  have hT_meas : Measurable T := measurable_betaComp _ _
  let pt : Fin 8 → ℝ := ![0, 1 / 6, 2 / 6, 3 / 6, 4 / 6, 3 / 4, 11 / 12, 1]
  let blk : Fin 7 → Set ℝ := fun i ↦ Ico (pt i.castSucc) (pt i.succ)
  have hpt_mono : Monotone pt := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp only [pt] <;> norm_num
  have hblk_union : (⋃ i ∈ (Finset.univ : Finset (Fin 7)), blk i) = Ico (0 : ℝ) 1 := by
    ext y; simp only [Finset.mem_univ, iUnion_true, mem_iUnion, blk, mem_Ico]
    refine ⟨fun ⟨i, hi0, hi1⟩ ↦ ⟨(hpt_mono (Fin.zero_le _)).trans hi0,
      hi1.trans_le (hpt_mono (Fin.le_last _))⟩, fun ⟨hy0, hy1⟩ ↦ ?_⟩
    by_cases h0 : y < 1 / 6; · exact ⟨0, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    by_cases h1 : y < 2 / 6; · exact ⟨1, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    by_cases h2 : y < 3 / 6; · exact ⟨2, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    by_cases h3 : y < 4 / 6; · exact ⟨3, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    by_cases h4 : y < 3 / 4; · exact ⟨4, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    by_cases h5 : y < 11 / 12; · exact ⟨5, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    exact ⟨6, by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
  have hblk_sub : ∀ i : Fin 7, blk i ⊆ Ico (0 : ℝ) 1 := fun i _ hy ↦
    ⟨(hpt_mono (Fin.zero_le _)).trans hy.1, hy.2.trans_le (hpt_mono (Fin.le_last _))⟩
  have hblk_disj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7))) blk := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      have hle : pt i.succ ≤ pt j.castSucc := hpt_mono (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      linarith [hy1.2, hy2.1]
    · refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      have hle : pt j.succ ≤ pt i.castSucc := hpt_mono (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      linarith [hy1.1, hy2.2]
  have hpre_eq : (T ⁻¹' B) ∩ Ico 0 1 =
      ⋃ i ∈ (Finset.univ : Finset (Fin 7)), (T ⁻¹' B) ∩ blk i := by
    ext y; simp only [mem_inter_iff, mem_preimage, Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨fun ⟨hyB, hyI⟩ ↦ ?_, fun ⟨i, hyB, hi⟩ ↦ ⟨hyB, hblk_sub i hi⟩⟩
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp (hblk_union ▸ hyI)
    exact ⟨i, hyB, hi⟩
  have hdisj' : PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7)))
      (fun i : Fin 7 ↦ (T ⁻¹' B) ∩ blk i) := fun i _ j _ hij ↦
    (hblk_disj (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij).mono inter_subset_right inter_subset_right
  rw [hpre_eq, lintegral_biUnion_finset hdisj' fun _ _ ↦
    (hB.preimage hT_meas).inter measurableSet_Ico, Fin.sum_univ_seven]
  have h0 : (∫⁻ y in (T ⁻¹' B) ∩ blk 0, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (4 / 21) * volume B := by
    rw [lintegral_piece_Ico (a := 6) (b := 0) (c := 8 / 7) (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches hx.1 (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_lt (hx.2.trans (by norm_num)))]
    dsimp only [pt]; norm_num [inter_eq_left.mpr hB_sub]
  have h1 : (∫⁻ y in (T ⁻¹' B) ∩ blk 1, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (4 / 21) * volume B := by
    rw [lintegral_piece_Ico (a := 6) (b := 1) (c := 8 / 7) (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_lt (hx.2.trans (by norm_num)))]
    dsimp only [pt]; norm_num [inter_eq_left.mpr hB_sub]
  have h2 : (∫⁻ y in (T ⁻¹' B) ∩ blk 2, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (4 / 21) * volume B := by
    rw [lintegral_piece_Ico (a := 6) (b := 2) (c := 8 / 7) (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_lt (by linarith [hx.2]))]
    dsimp only [pt]; norm_num [inter_eq_left.mpr hB_sub]
  have h3 : (∫⁻ y in (T ⁻¹' B) ∩ blk 3, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (1 / 7) * volume B := by
    rw [lintegral_piece_Ico (a := 6) (b := 3) (c := 6 / 7) (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_ge (by linarith [hx.1]))]
    dsimp only [pt]; norm_num [inter_eq_left.mpr hB_sub]
  have h4 : (∫⁻ y in (T ⁻¹' B) ∩ blk 4, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (1 / 7) * volume (B ∩ Ico 0 (1 / 2)) := by
    rw [lintegral_piece_Ico (a := 6) (b := 4) (c := 6 / 7) (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_ge (by linarith [hx.1]))]
    dsimp only [pt]; norm_num
  have h5 : (∫⁻ y in (T ⁻¹' B) ∩ blk 5, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (1 / 7) * volume B := by
    rw [lintegral_piece_Ico (a := 6) (b := 9 / 2) (c := 6 / 7)
      (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) (hx.2.trans (by norm_num))]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_ge (by linarith [hx.1]))]
    dsimp only [pt]; norm_num [inter_eq_left.mpr hB_sub]
  have h6 : (∫⁻ y in (T ⁻¹' B) ∩ blk 6, ENNReal.ofReal (f y) ∂volume) =
      ENNReal.ofReal (1 / 7) * volume (B ∩ Ico 0 (1 / 2)) := by
    rw [lintegral_piece_Ico (a := 6) (b := 11 / 2) (c := 6 / 7)
      (by norm_num) (by norm_num) hT_meas hB
      (fun x hx ↦ by
        dsimp only [T, blk, pt] at hx ⊢; norm_num at hx
        rw [betaComp_nine_half_four_thirds_branches (by linarith [hx.1]) hx.2]
        split_ifs <;> linarith)
      (fun _ hx ↦ by
        dsimp only [blk, pt] at hx; norm_num at hx
        exact hf_ge (by linarith [hx.1]))]
    dsimp only [pt]; norm_num
  rw [h0, h1, h2, h3, h4, h5, h6]
  clear_value f T
  have hc1 : ENNReal.ofReal (4 / 21) + ENNReal.ofReal (4 / 21) + ENNReal.ofReal (4 / 21) +
      ENNReal.ofReal (1 / 7) + ENNReal.ofReal (1 / 7) = ENNReal.ofReal (6 / 7) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hc2 : ENNReal.ofReal (1 / 7) + ENNReal.ofReal (1 / 7) = ENNReal.ofReal (2 / 7) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  calc ENNReal.ofReal (4 / 21) * volume B + ENNReal.ofReal (4 / 21) * volume B +
        ENNReal.ofReal (4 / 21) * volume B + ENNReal.ofReal (1 / 7) * volume B +
        ENNReal.ofReal (1 / 7) * volume (B ∩ Ico 0 (1 / 2)) +
        ENNReal.ofReal (1 / 7) * volume B +
        ENNReal.ofReal (1 / 7) * volume (B ∩ Ico 0 (1 / 2))
      = (ENNReal.ofReal (4 / 21) + ENNReal.ofReal (4 / 21) + ENNReal.ofReal (4 / 21) +
          ENNReal.ofReal (1 / 7) + ENNReal.ofReal (1 / 7)) * volume B +
        (ENNReal.ofReal (1 / 7) + ENNReal.ofReal (1 / 7)) * volume (B ∩ Ico 0 (1 / 2)) := by
          ring
    _ = ENNReal.ofReal (6 / 7) * volume B +
        ENNReal.ofReal (2 / 7) * volume (B ∩ Ico 0 (1 / 2)) := by rw [hc1, hc2]

/-- **Example 1 (`\label{ex:nonequalmeasures}`, second density)**:
the unique ACIP `betaCompMeasure (9 / 2) (4 / 3)` of $T_{\frac{9}{2}} \circ T_{\frac{4}{3}}$ has
density `exampleDensityTwo` $= \frac{6}{7}(1 + \frac{1}{3}\mathbf{1}_{[0, 1/2)})$ on $[0, 1)$. -/
theorem betaCompMeasure_nine_half_four_thirds :
    betaCompMeasure ((9 : ℝ) / 2) ((4 : ℝ) / 3) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (exampleDensityTwo x) := by
  set f : ℝ → ℝ := exampleDensityTwo
  set μ : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
  set T : ℝ → ℝ := betaComp ((9 : ℝ) / 2) ((4 : ℝ) / 3)
  have hf_lt : ∀ {x : ℝ}, x < 1 / 2 → f x = 8 / 7 := fun hx ↦ by
    dsimp only [f, exampleDensityTwo]; simp only [hx, ↓reduceIte]; norm_num
  have hf_ge : ∀ {x : ℝ}, 1 / 2 ≤ x → f x = 6 / 7 := fun hx ↦ by
    dsimp only [f, exampleDensityTwo]; simp only [not_lt.mpr hx, ↓reduceIte]; norm_num
  have h_step_repr : ∀ x ∈ Ico (0 : ℝ) 1,
      ENNReal.ofReal (f x) =
        ENNReal.ofReal (6 / 7) +
          (Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ ENNReal.ofReal (2 / 7)) x := by
    intro x hx
    by_cases h1 : x < 1 / 2
    · rw [hf_lt h1, Set.indicator_of_mem (show x ∈ Ico (0 : ℝ) (1 / 2) from ⟨hx.1, h1⟩),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [hf_ge (not_lt.mp h1),
        Set.indicator_of_notMem (show x ∉ Ico (0 : ℝ) (1 / 2) from fun h ↦ h1 h.2), add_zero]
  have hint_B : ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ Ico (0 : ℝ) 1 →
      (∫⁻ x in B, ENNReal.ofReal (f x) ∂volume) =
        ENNReal.ofReal (6 / 7) * volume B +
          ENNReal.ofReal (2 / 7) * volume (B ∩ Ico (0 : ℝ) (1 / 2)) := by
    intro B hB hBI
    rw [setLIntegral_congr_fun hB (fun x hx ↦ h_step_repr x (hBI hx)),
      lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      setLIntegral_const, inter_comm (Ico 0 (1 / 2)) B]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hint_B measurableSet_Ico Subset.rfl,
      inter_eq_right.mpr (Ico_subset_Ico_right (by norm_num)),
      Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hμ_ac : μ ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hmp : MeasurePreserving T μ μ := by
    have hT_meas : Measurable T := measurable_betaComp _ _
    refine ⟨hT_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hT_meas hA]
    dsimp only [μ]
    rw [withDensity_apply _ (hA.preimage hT_meas),
      Measure.restrict_restrict (hA.preimage hT_meas),
      withDensity_apply _ hA, Measure.restrict_restrict hA]
    let B : Set ℝ := A ∩ Ico 0 1
    have hB : MeasurableSet B := hA.inter measurableSet_Ico
    have hB_pre : (T ⁻¹' A) ∩ Ico 0 1 = (T ⁻¹' B) ∩ Ico 0 1 := by
      ext y; simp only [mem_inter_iff, mem_preimage, B]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, betaComp_mem_Ico _ _ y⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hB_pre, lintegral_nine_half_four_thirds_pieces hB inter_subset_right,
      hint_B hB inter_subset_right]
  exact ((eq_betaCompMeasure_iff (by norm_num : 1 < (9 : ℝ) / 2)
    (by norm_num : 1 < (4 : ℝ) / 3) (μ := μ)).mpr ⟨hμ_prob, hmp, hμ_ac⟩).symm

/-- **Example 1 (`\label{ex:nonequalmeasures}`, non-equality of invariant measures)**:
although $T_{\frac{3}{2}\circ\frac{4}{3}}$ and $T_{\frac{9}{2}\circ\frac{4}{3}}$ share the same
discontinuity orbit $\{1, 1/2, 0\}$, their invariant measures differ:
$\mu_{\frac{3}{2}\circ\frac{4}{3}} \ne \mu_{\frac{9}{2}\circ\frac{4}{3}}$, and hence
$\mu_{(4/3, 3/2)} \ne \mu_{(4/3, 9/2)}$ and $\mu_{(3/2, 4/3)} \ne \mu_{(9/2, 4/3)}$. -/
theorem example_nonequal_measures :
    betaCompMeasure ((3 : ℝ) / 2) ((4 : ℝ) / 3) ≠ betaCompMeasure ((9 : ℝ) / 2) ((4 : ℝ) / 3) ∧
    pairAlternateBaseMeasure ((4 : ℝ) / 3) ((3 : ℝ) / 2) ≠
      pairAlternateBaseMeasure ((4 : ℝ) / 3) ((9 : ℝ) / 2) ∧
    pairAlternateBaseMeasure ((3 : ℝ) / 2) ((4 : ℝ) / 3) ≠
      pairAlternateBaseMeasure ((9 : ℝ) / 2) ((4 : ℝ) / 3) := by
  have hcomp_ne : betaCompMeasure ((3 : ℝ) / 2) ((4 : ℝ) / 3) ≠
      betaCompMeasure ((9 : ℝ) / 2) ((4 : ℝ) / 3) := by
    intro heq
    have heval := congr_arg (fun μ : Measure ℝ ↦ μ (Ico (0 : ℝ) (1 / 2))) heq
    rw [betaCompMeasure_three_half_four_thirds, betaCompMeasure_nine_half_four_thirds,
      withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_right (by norm_num))] at heval
    have h1 : (∫⁻ x in Ico (0 : ℝ) (1 / 2), ENNReal.ofReal (exampleDensityOne x) ∂volume) =
        ENNReal.ofReal (2 / 3) := by
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (exampleDensityOne x))
          (fun _ ↦ ENNReal.ofReal (4 / 3)) (Ico (0 : ℝ) (1 / 2)) := fun x hx ↦ by
        dsimp only [exampleDensityOne]; simp only [hx.2, ↓reduceIte]; norm_num
      rw [setLIntegral_congr_fun measurableSet_Ico hcongr, setLIntegral_const, Real.volume_Ico,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h2 : (∫⁻ x in Ico (0 : ℝ) (1 / 2), ENNReal.ofReal (exampleDensityTwo x) ∂volume) =
        ENNReal.ofReal (4 / 7) := by
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (exampleDensityTwo x))
          (fun _ ↦ ENNReal.ofReal (8 / 7)) (Ico (0 : ℝ) (1 / 2)) := fun x hx ↦ by
        dsimp only [exampleDensityTwo]; simp only [hx.2, ↓reduceIte]; norm_num
      rw [setLIntegral_congr_fun measurableSet_Ico hcongr, setLIntegral_const, Real.volume_Ico,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h1, h2] at heval
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp heval
    norm_num at hreal
  refine ⟨hcomp_ne, fun hpair1 ↦ ?_, fun hpair2 ↦ ?_⟩
  · rw [pairAlternateBaseMeasure_eq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      at hpair1
    exact hcomp_ne hpair1.1
  · rw [pairAlternateBaseMeasure_eq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      at hpair2
    exact hcomp_ne hpair2.2

/-! ### Conjecture 1 and Its Refutation -/

/-- **Conjecture 1 (`arXiv:2603.12877v1`, Section 4)**:
all pairs of pairs $(\beta_1, \beta_2), (\beta_3, \beta_4) \in \mathbb{R}_{>1}^2$ for which
$\mu_{(\beta_1, \beta_2)} = \mu_{(\beta_3, \beta_4)}$ are characterized by Theorem 1.2 (up to
the trivial integer-base coincidence where all coordinates are integers $\ge 2$). -/
def AlternateBaseCoincidenceConjecture : Prop :=
  ∀ {β₁ β₂ β₃ β₄ : ℝ}, 1 < β₁ → 1 < β₂ → 1 < β₃ → 1 < β₄ →
    pairAlternateBaseMeasure β₁ β₂ = pairAlternateBaseMeasure β₃ β₄ →
      ((∃ n₁ n₂ n₃ n₄ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ 2 ≤ n₃ ∧ 2 ≤ n₄ ∧
          β₁ = n₁ ∧ β₂ = n₂ ∧ β₃ = n₃ ∧ β₄ = n₄) ∨
        (β₁ = β₃ ∧ β₂ = β₄) ∨
        (∃ p q k l : ℕ, 1 < q ∧ q < p ∧ Nat.Coprime p q ∧ 1 ≤ k ∧ 1 ≤ l ∧
          ((β₁ = (p : ℝ) / (q : ℝ) ∧ β₃ = (p : ℝ) / (q : ℝ) ∧
              β₂ = (k * q : ℕ) ∧ β₄ = (l * q : ℕ)) ∨
           (β₂ = (p : ℝ) / (q : ℝ) ∧ β₄ = (p : ℝ) / (q : ℝ) ∧
              β₁ = (k * q : ℕ) ∧ β₃ = (l * q : ℕ)))))

@[simp]
lemma AlternateBaseCoincidenceConjecture_def :
    AlternateBaseCoincidenceConjecture ↔
      ∀ {β₁ β₂ β₃ β₄ : ℝ}, 1 < β₁ → 1 < β₂ → 1 < β₃ → 1 < β₄ →
        pairAlternateBaseMeasure β₁ β₂ = pairAlternateBaseMeasure β₃ β₄ →
          ((∃ n₁ n₂ n₃ n₄ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ 2 ≤ n₃ ∧ 2 ≤ n₄ ∧
              β₁ = n₁ ∧ β₂ = n₂ ∧ β₃ = n₃ ∧ β₄ = n₄) ∨
            (β₁ = β₃ ∧ β₂ = β₄) ∨
            (∃ p q k l : ℕ, 1 < q ∧ q < p ∧ Nat.Coprime p q ∧ 1 ≤ k ∧ 1 ≤ l ∧
              ((β₁ = (p : ℝ) / (q : ℝ) ∧ β₃ = (p : ℝ) / (q : ℝ) ∧
                  β₂ = (k * q : ℕ) ∧ β₄ = (l * q : ℕ)) ∨
               (β₂ = (p : ℝ) / (q : ℝ) ∧ β₄ = (p : ℝ) / (q : ℝ) ∧
                  β₁ = (k * q : ℕ) ∧ β₃ = (l * q : ℕ))))) :=
  Iff.rfl

/-- Whenever two bases $\alpha, \beta > 1$ share the same Rényi–Parry measure
$\mu_\alpha = \mu_\beta$, all four alternate-base measures built from $\{\alpha, \beta\}$
coincide: $\mu_{(\alpha,\alpha)} = \mu_{(\alpha,\beta)} = \mu_{(\beta,\alpha)} =
\mu_{(\beta,\beta)}$. -/
theorem pairAlternateBaseMeasure_eq_of_parryMeasure_eq {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hparry : parryMeasure α = parryMeasure β) :
    pairAlternateBaseMeasure α α = pairAlternateBaseMeasure α β ∧
    pairAlternateBaseMeasure α β = pairAlternateBaseMeasure β α ∧
    pairAlternateBaseMeasure β α = pairAlternateBaseMeasure β β := by
  have hprob : IsProbabilityMeasure (parryMeasure α) := isProbabilityMeasure_parryMeasure hα
  have hac : parryMeasure α ≪ volume := by
    rw [parryMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hmp_α : MeasurePreserving (betaMap α) (parryMeasure α) (parryMeasure α) :=
    measurePreserving_betaMap_parryMeasure hα
  have hmp_β : MeasurePreserving (betaMap β) (parryMeasure α) (parryMeasure α) :=
    hparry ▸ measurePreserving_betaMap_parryMeasure hβ
  have h_comp : ∀ {a b : ℝ}, 1 < a → 1 < b →
      MeasurePreserving (betaMap a) (parryMeasure α) (parryMeasure α) →
      MeasurePreserving (betaMap b) (parryMeasure α) (parryMeasure α) →
      betaCompMeasure a b = parryMeasure α := fun ha hb hma hmb ↦ by
    refine ((eq_betaCompMeasure_iff ha hb).mpr ⟨hprob, ?_, hac⟩).symm
    rw [betaComp_def]
    exact hma.comp hmb
  have h_αα := h_comp hα hα hmp_α hmp_α
  have h_αβ := h_comp hα hβ hmp_α hmp_β
  have h_βα := h_comp hβ hα hmp_β hmp_α
  have h_ββ := h_comp hβ hβ hmp_β hmp_β
  refine ⟨?_, ?_, ?_⟩
  · rw [pairAlternateBaseMeasure_eq_iff hα hα hα hβ]
    exact ⟨h_αα.trans h_βα.symm, h_αα.trans h_αβ.symm⟩
  · rw [pairAlternateBaseMeasure_eq_iff hα hβ hβ hα]
    exact ⟨h_βα.trans h_αβ.symm, h_αβ.trans h_βα.symm⟩
  · rw [pairAlternateBaseMeasure_eq_iff hβ hα hβ hβ]
    exact ⟨h_αβ.trans h_ββ.symm, h_βα.trans h_ββ.symm⟩

/-- Concrete irrational counterexample family for Conjecture 1: for $\varphi = (1 + \sqrt{5})/2$
and $\psi = (3 + \sqrt{5})/2$, both are irrational numbers $> 1$ with $\varphi \ne \psi$ and
$\mu_{(\varphi, \varphi)} = \mu_{(\psi, \psi)} = \mu_{(\varphi, \psi)}$. -/
theorem pairAlternateBaseMeasure_goldenRatio_eq :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let ψ : ℝ := (3 + Real.sqrt 5) / 2
    1 < φ ∧ 1 < ψ ∧ Irrational φ ∧ Irrational ψ ∧ φ ≠ ψ ∧
    pairAlternateBaseMeasure φ φ = pairAlternateBaseMeasure ψ ψ ∧
    pairAlternateBaseMeasure φ φ = pairAlternateBaseMeasure φ ψ := by
  dsimp only
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set ψ : ℝ := (3 + Real.sqrt 5) / 2
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hψ_eq : ψ = φ + 1 := by dsimp only [φ, ψ]; ring
  have hψ_gt1 : 1 < ψ := by linarith
  have hφ_irr : Irrational φ := Real.goldenRatio_irrational
  have hψ_irr : Irrational ψ := by
    rw [hψ_eq]
    simpa using hφ_irr.add_ratCast 1
  have hne : φ ≠ ψ := by linarith
  have hpair :=
    pairAlternateBaseMeasure_eq_of_parryMeasure_eq hφ_gt1 hψ_gt1 parryMeasure_goldenRatio_eq
  exact ⟨hφ_gt1, hψ_gt1, hφ_irr, hψ_irr, hne,
    hpair.1.trans (hpair.2.1.trans hpair.2.2), hpair.1⟩

/-- **Unconditional refutation of Conjecture 1**: `AlternateBaseCoincidenceConjecture` is false
under standard Lean axioms, as witnessed by the golden-ratio pair $(\varphi, \varphi)$ and
$(\psi, \psi)$ with $\psi = \varphi + 1$. -/
theorem not_alternateBaseCoincidenceConjecture : ¬ AlternateBaseCoincidenceConjecture := by
  intro hconj
  obtain ⟨hφ_gt1, hψ_gt1, hφ_irr, _, hne, hφφ_ψψ, _⟩ := pairAlternateBaseMeasure_goldenRatio_eq
  rcases hconj hφ_gt1 hφ_gt1 hψ_gt1 hψ_gt1 hφφ_ψψ with
    ⟨n₁, _, _, _, _, _, _, _, h1, _, _, _⟩ | ⟨h13, _⟩ |
    ⟨p, q, k, _, _, _, _, _, _, ⟨h1, _, _, _⟩ | ⟨_, _, h1, _⟩⟩
  · exact hφ_irr.ne_nat n₁ h1
  · exact hne h13
  · exact hφ_irr.ne_rat ((p : ℚ) / (q : ℚ)) (by push_cast; exact h1)
  · exact hφ_irr.ne_nat (k * q) h1

end Papers.arxiv_2603_12877
