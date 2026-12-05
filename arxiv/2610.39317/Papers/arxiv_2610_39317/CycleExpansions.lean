module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.TriangleFreeLocal

/-!
# Explicit Cycle Expansions for `C_4` and `C_5`

Explicit one-root and two-root star expansions, remainder estimates, degree-polynomial coercivity,
and local cut-norm recovery bounds for the four-cycle `C_4` and five-cycle `C_5`, from Appendix A
of Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».cycleFour_edgeFinset_card`,
  `Papers.«arxiv-2610.39317».starCount_cycleFour_two`,
  `Papers.«arxiv-2610.39317».starCount_cycleFour_of_three_le`,
  `Papers.«arxiv-2610.39317».twoStarRatio_cycleFour`,
  `Papers.«arxiv-2610.39317».cycleFour_cliqueFree_three`: Combinatorial star parameters and
  triangle-freeness for `C_4`.
* `Papers.«arxiv-2610.39317».cycleFive_edgeFinset_card`,
  `Papers.«arxiv-2610.39317».starCount_cycleFive_two`,
  `Papers.«arxiv-2610.39317».starCount_cycleFive_of_three_le`,
  `Papers.«arxiv-2610.39317».twoStarRatio_cycleFive`,
  `Papers.«arxiv-2610.39317».cycleFive_cliqueFree_three`,
  `Papers.«arxiv-2610.39317».cycleFive_cycleFour_free`: Combinatorial star parameters,
  triangle-freeness, and `C_4`-freeness for `C_5`.
* `Papers.«arxiv-2610.39317».cycleFourOneRootDensity`,
  `Papers.«arxiv-2610.39317».cycleFourOneRootDensity_def`,
  `Papers.«arxiv-2610.39317».cycleFourOneRootDensity_nonneg`,
  `Papers.«arxiv-2610.39317».integral_cycleFourOneRootDensity_eq_tracePowFour`: One-root
  four-cycle density `b(x) = ∫ (U^2(x, z))^2 dμ(z)`, nonnegativity, and `∫ b dμ = tr(T_U^4)`.
* `Papers.«arxiv-2610.39317».cycleFourRemOne`, `Papers.«arxiv-2610.39317».cycleFourRemOne_def`,
  `Papers.«arxiv-2610.39317».avgRootedOneDensity_cycleFour_eq`,
  `Papers.«arxiv-2610.39317».integral_abs_cycleFourRemOne_le`: Explicit expansion
  `R_{C_4} = 2 p^3 (a + μ_1) + p^2 (a^2 + 2 T a + A_2) + ℰ_1` with
  `‖ℰ_1‖_1 ≤ (8 p^2 + 64 p) d^2 + 8 K_G d^{3/2}`.
* `Papers.«arxiv-2610.39317».cycleFourRemTwo`, `Papers.«arxiv-2610.39317».cycleFourRemTwo_def`,
  `Papers.«arxiv-2610.39317».avgRootedTwoDensity_cycleFour_eq`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_cycleFourRemTwo_le`,
  `Papers.«arxiv-2610.39317».cycleFour_local`: Two-root `C_4` expansion
  `M_{C_4} = (2/3) p^3 U + (2/3) p^2 U^2 + ℰ_2`, remainder bound `‖ℰ_2‖_□ ≤ C (d^{3/2} + ‖a‖_1)`,
  and local recovery `d ≤ C_p (ξ + d^{3/2})`.
* `Papers.«arxiv-2610.39317».cycleFiveDegPoly`, `Papers.«arxiv-2610.39317».cycleFiveDegPoly_def`,
  `Papers.«arxiv-2610.39317».starDegreePoly_cycleFive_eq`,
  `Papers.«arxiv-2610.39317».cycleFiveDegPoly_coercive`: Explicit `C_5` degree polynomial
  `Φ_{C_5}(t) = 5 p^3 t (2 p + t)` and coercivity `5 p^4 t^2 ≤ t Φ_{C_5}(t)` for `t ≥ -p`.
* `Papers.«arxiv-2610.39317».cycleFiveRemOne`, `Papers.«arxiv-2610.39317».cycleFiveRemOne_def`,
  `Papers.«arxiv-2610.39317».cycleFiveRemTwo`, `Papers.«arxiv-2610.39317».cycleFiveRemTwo_def`,
  `Papers.«arxiv-2610.39317».avgRootedOneDensity_cycleFive_eq`,
  `Papers.«arxiv-2610.39317».cycleFive_nonstar_hasInduced_P4_or_twoK2`,
  `Papers.«arxiv-2610.39317».integral_abs_cycleFiveRemOne_le`,
  `Papers.«arxiv-2610.39317».avgRootedTwoDensity_cycleFive_eq`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_cycleFiveRemTwo_le`,
  `Papers.«arxiv-2610.39317».cycleFive_local`: Explicit `C_5` expansions
  `R_{C_5} = p^4 (2 a + 3 μ_1) + p^3 (a^2 + 2 T a + 2 A_2) + ℱ_1`,
  `M_{C_5} = (1/2) p^4 U + (1/2) p^3 U^2 + ℱ_2`, quadratic remainder bounds, and local recovery
  `d ≤ C_p (ξ + d^2)`.

## Source correspondence

Appendix A (`sec:fourcycle`, `eq:c4root`) of
`linear_quasirandomness_clean.tex` (`arXiv:2610.39317`).
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

universe u

section CombinatorialParameters

/-- `C_4` has `4` edges. -/
theorem cycleFour_edgeFinset_card : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide

/-- `C_4` has `4` two-edge stars (`s_2 = 4`). -/
theorem starCount_cycleFour_two : starCount (SimpleGraph.cycleGraph 4) 2 = 4 := by
  rw [starCount_def]; decide

/-- `C_4` has no `k`-edge stars for `k ≥ 3`. -/
theorem starCount_cycleFour_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    starCount (SimpleGraph.cycleGraph 4) k = 0 := by
  rw [starCount_def]
  exact Finset.sum_eq_zero fun v _ ↦ by
    have hv : (SimpleGraph.cycleGraph 4).degree v = 2 := by fin_cases v <;> decide
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- For `C_4`, `κ = s_2 / (m p) = p⁻¹`. -/
theorem twoStarRatio_cycleFour {p : ℝ} :
    twoStarRatio (SimpleGraph.cycleGraph 4) p = p⁻¹ := by
  rw [twoStarRatio_def, starCount_cycleFour_two, cycleFour_edgeFinset_card]
  norm_num; field_simp

/-- `C_4` is triangle-free. -/
theorem cycleFour_cliqueFree_three : (SimpleGraph.cycleGraph 4).CliqueFree 3 := by
  have hdec : ∀ a b c : Fin 4, (SimpleGraph.cycleGraph 4).Adj a b →
      (SimpleGraph.cycleGraph 4).Adj b c → (SimpleGraph.cycleGraph 4).Adj a c → False := by decide
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact hdec a b c (hs.1 (by simp) (by simp) hab) (hs.1 (by simp) (by simp) hbc)
    (hs.1 (by simp) (by simp) hac)

/-- `C_5` has `5` edges. -/
theorem cycleFive_edgeFinset_card : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by decide

/-- `C_5` has `5` two-edge stars (`s_2 = 5`). -/
theorem starCount_cycleFive_two : starCount (SimpleGraph.cycleGraph 5) 2 = 5 := by
  rw [starCount_def]; decide

/-- `C_5` has no `k`-edge stars for `k ≥ 3`. -/
theorem starCount_cycleFive_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    starCount (SimpleGraph.cycleGraph 5) k = 0 := by
  rw [starCount_def]
  exact Finset.sum_eq_zero fun v _ ↦ by
    have hv : (SimpleGraph.cycleGraph 5).degree v = 2 := by fin_cases v <;> decide
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- For `C_5`, `κ = s_2 / (m p) = p⁻¹`. -/
theorem twoStarRatio_cycleFive {p : ℝ} :
    twoStarRatio (SimpleGraph.cycleGraph 5) p = p⁻¹ := by
  rw [twoStarRatio_def, starCount_cycleFive_two, cycleFive_edgeFinset_card]
  norm_num; field_simp

/-- `C_5` is triangle-free. -/
theorem cycleFive_cliqueFree_three : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  have hdec : ∀ a b c : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
      (SimpleGraph.cycleGraph 5).Adj b c → (SimpleGraph.cycleGraph 5).Adj a c → False := by decide
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact hdec a b c (hs.1 (by simp) (by simp) hab) (hs.1 (by simp) (by simp) hbc)
    (hs.1 (by simp) (by simp) hac)

/-- `C_5` contains no four-cycle `C_4`. -/
theorem cycleFive_cycleFour_free : (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 5) := by
  have hdec : ∀ a b c d : Fin 5, a ≠ c → b ≠ d →
      (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj b c →
      (SimpleGraph.cycleGraph 5).Adj c d → (SimpleGraph.cycleGraph 5).Adj d a → False := by decide
  rintro ⟨f, hf⟩
  exact hdec (f 0) (f 1) (f 2) (f 3)
    (fun h ↦ absurd (hf h) (by decide)) (fun h ↦ absurd (hf h) (by decide))
    (f.map_adj (by decide)) (f.map_adj (by decide))
    (f.map_adj (by decide)) (f.map_adj (by decide))

end CombinatorialParameters

section FourCycleDefs

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- One-root four-cycle density `b(x) = ∫ (U^2(x, z))^2 dμ(z)` of a kernel `U`. -/
noncomputable def cycleFourOneRootDensity (U : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ z, (kernelComp μ U U x z) ^ 2 ∂μ

/-- Unfolding lemma for `cycleFourOneRootDensity`. -/
theorem cycleFourOneRootDensity_def (U : Ω → Ω → ℝ) (x : Ω) :
    cycleFourOneRootDensity μ U x = ∫ z, (kernelComp μ U U x z) ^ 2 ∂μ := by rfl

/-- Pointwise nonnegativity `0 ≤ b(x)`. -/
theorem cycleFourOneRootDensity_nonneg (U : Ω → Ω → ℝ) (x : Ω) :
    0 ≤ cycleFourOneRootDensity μ U x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Integral identity `∫ b(x) dμ(x) = tr(T_U^4)` for a symmetric kernel `U`. -/
theorem integral_cycleFourOneRootDensity_eq_tracePowFour [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure μ] {U : Ω → Ω → ℝ} (hUs : ∀ x y, U x y = U y x) :
    ∫ x, cycleFourOneRootDensity μ U x ∂μ = tracePowFour μ U := by
  simp_rw [cycleFourOneRootDensity_def]
  exact (tracePowFour_eq_integral_comp_sq μ hUs).symm

/-- Explicit one-root remainder `ℰ_1 = 2 p^2 μ_1 a + 2 p (T^2 a + a T a) + b` for `C_4`. -/
noncomputable def cycleFourRemOne (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) : ℝ :=
  let U := fun a b ↦ W a b - p
  let a := kernelOp μ U (fun _ ↦ 1)
  let μ₁ := ∫ y, a y ∂μ
  2 * p ^ 2 * μ₁ * a x +
    2 * p * (kernelOp μ U (kernelOp μ U a) x + a x * kernelOp μ U a x) +
    cycleFourOneRootDensity μ U x

/-- Unfolding lemma for `cycleFourRemOne`. -/
theorem cycleFourRemOne_def (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) :
    cycleFourRemOne μ W p x =
      let U := fun a b ↦ W a b - p
      let a := kernelOp μ U (fun _ ↦ 1)
      2 * p ^ 2 * (∫ y, a y ∂μ) * a x +
        2 * p * (kernelOp μ U (kernelOp μ U a) x + a x * kernelOp μ U a x) +
        cycleFourOneRootDensity μ U x := by rfl

/-- Explicit two-root remainder `ℰ_2 = M_{C_4} - (2/3) p^3 U - (2/3) p^2 U^2` for `C_4`. -/
noncomputable def cycleFourRemTwo (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) : ℝ :=
  let U := fun a b ↦ W a b - p
  avgRootedTwoDensity μ (SimpleGraph.cycleGraph 4) W p x y -
    (2 / 3 : ℝ) * p ^ 3 * U x y - (2 / 3 : ℝ) * p ^ 2 * kernelComp μ U U x y

/-- Unfolding lemma for `cycleFourRemTwo`. -/
theorem cycleFourRemTwo_def (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) :
    cycleFourRemTwo μ W p x y =
      let U := fun a b ↦ W a b - p
      avgRootedTwoDensity μ (SimpleGraph.cycleGraph 4) W p x y -
        (2 / 3 : ℝ) * p ^ 3 * U x y - (2 / 3 : ℝ) * p ^ 2 * kernelComp μ U U x y := by rfl

/-- Explicit averaged two-root expansion for `C_4`:
`M_{C_4} = (2/3) p^3 U + (2/3) p^2 U^2 + ℰ_2`. -/
theorem avgRootedTwoDensity_cycleFour_eq (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) :
    let U := fun a b ↦ W a b - p
    avgRootedTwoDensity μ (SimpleGraph.cycleGraph 4) W p x y =
      (2 / 3 : ℝ) * p ^ 3 * U x y + (2 / 3 : ℝ) * p ^ 2 * kernelComp μ U U x y +
        cycleFourRemTwo μ W p x y := by
  dsimp only; rw [cycleFourRemTwo_def]; ring

end FourCycleDefs

section FourCycleFintypeHelpers

private lemma pi_real_singleton_c {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω) :
    (Measure.pi fun _ : ι ↦ μ).real {z} = ∏ i : ι, μ.real {z i} := by
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma sum3_swap12 {Ω : Type*} [Fintype Ω] (f : Ω → Ω → Ω → ℝ) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, f a b c) = ∑ a : Ω, ∑ b : Ω, ∑ c : Ω, f b a c :=
  Finset.sum_comm

private lemma sum3_swap23 {Ω : Type*} [Fintype Ω] (f : Ω → Ω → Ω → ℝ) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, f a b c) = ∑ a : Ω, ∑ b : Ω, ∑ c : Ω, f a c b :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma int_eq_sum_c (f : Ω → ℝ) : ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma rootedOne_fin4_sum (F : SimpleGraph (Fin 4)) [dF : DecidableRel F.Adj]
    (U : Ω → Ω → ℝ) (v : Fin 4) (x : Ω) :
    rootedOneDensity μ F U v x =
      ∑ a : Ω, ∑ b : Ω, ∑ c : Ω,
        μ.real {a} * μ.real {b} * μ.real {c} *
          ∏ e ∈ F.edgeFinset,
            kernelEdgeFactor U
              (fun u : Fin 4 ↦
                if u = v then x
                else if u = v + 1 then a
                else if u = v + 2 then b
                else c) e := by
  rw [rootedOneDensity_def, integral_fintype Integrable.of_finite]
  have h01 : v + 1 ≠ v := by revert v; decide
  have h02 : v + 2 ≠ v := by revert v; decide
  have h03 : v + 3 ≠ v := by revert v; decide
  have h12 : v + 1 ≠ v + 2 := by revert v; decide
  have h13 : v + 1 ≠ v + 3 := by revert v; decide
  have h23 : v + 2 ≠ v + 3 := by revert v; decide
  have hmem : ∀ u : Fin 4, u = v ∨ u = v + 1 ∨ u = v + 2 ∨ u = v + 3 := by revert v; decide
  let e3 : (Ω × Ω × Ω) ≃ ({u : Fin 4 // u ≠ v} → Ω) :=
    { toFun := fun q u ↦
        if u.1 = v + 1 then q.1 else if u.1 = v + 2 then q.2.1 else q.2.2
      invFun := fun y ↦ (y ⟨v + 1, h01⟩, y ⟨v + 2, h02⟩, y ⟨v + 3, h03⟩)
      left_inv := fun ⟨a, b, c⟩ ↦ by simp [h12.symm, h13.symm, h23.symm]
      right_inv := fun y ↦ funext fun ⟨u, hu⟩ ↦ by
        rcases hmem u with rfl | rfl | rfl | rfl
        · exact absurd rfl hu
        · simp
        · simp [h12.symm]
        · simp [h13.symm, h23.symm] }
  rw [← Fintype.sum_equiv e3 _ _ (fun _ ↦ rfl)]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  have hpi : (Measure.pi fun _ : {u : Fin 4 // u ≠ v} ↦ μ).real {e3 (a, b, c)} =
      μ.real {a} * μ.real {b} * μ.real {c} := by
    rw [pi_real_singleton_c μ]
    have hset : (Finset.univ : Finset {u : Fin 4 // u ≠ v}) =
        {⟨v + 1, h01⟩, ⟨v + 2, h02⟩, ⟨v + 3, h03⟩} := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      rcases hmem u with rfl | rfl | rfl | rfl
      · exact absurd rfl hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [hset, Finset.prod_insert (by simp [Subtype.ext_iff, h12, h13]),
      Finset.prod_insert (by simp [Subtype.ext_iff, h23]), Finset.prod_singleton]
    simp [e3, h12.symm, h13.symm, h23.symm, mul_assoc]
  have hfn : (fun u : Fin 4 ↦ if h : u = v then x else e3 (a, b, c) ⟨u, h⟩) =
      fun u : Fin 4 ↦ if u = v then x else if u = v + 1 then a
        else if u = v + 2 then b else c :=
    funext fun u ↦ by by_cases h : u = v <;> simp [h, e3]
  rw [smul_eq_mul, hpi, hfn]

private lemma sum3_match_eq (U : Ω → Ω → ℝ) (x : Ω) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, μ.real {a} * μ.real {b} * μ.real {c} * (U x a * U b c)) =
      (∫ y, kernelOp μ U (fun _ ↦ 1) y ∂μ) * kernelOp μ U (fun _ ↦ 1) x := by
  simp only [kernelOp_def, int_eq_sum_c, Finset.sum_mul, Finset.mul_sum, mul_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum3_p4_end_eq (U : Ω → Ω → ℝ) (x : Ω) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, μ.real {a} * μ.real {b} * μ.real {c} *
      (U x a * U a b * U b c)) =
      kernelOp μ U (kernelOp μ U (kernelOp μ U (fun _ ↦ 1))) x := by
  simp only [kernelOp_def, int_eq_sum_c, Finset.mul_sum, mul_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum3_p4_mid_eq (U : Ω → Ω → ℝ) (x : Ω) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, μ.real {a} * μ.real {b} * μ.real {c} *
      (U x a * U x b * U b c)) =
      kernelOp μ U (fun _ ↦ 1) x * kernelOp μ U (kernelOp μ U (fun _ ↦ 1)) x := by
  simp only [kernelOp_def, int_eq_sum_c, Finset.sum_mul, Finset.mul_sum, mul_one]
  rw [sum3_swap12, sum3_swap23]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum3_c4_eq {U : Ω → Ω → ℝ} (hUs : ∀ x y, U x y = U y x) (x : Ω) :
    (∑ a : Ω, ∑ b : Ω, ∑ c : Ω, μ.real {a} * μ.real {b} * μ.real {c} *
      (U x a * U a b * U b c * U c x)) = cycleFourOneRootDensity μ U x := by
  simp only [cycleFourOneRootDensity_def, kernelComp_def, int_eq_sum_c, sq,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum3_swap12]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun c _ ↦ by rw [hUs b c, hUs c x]; ring

end FourCycleFintypeHelpers

section FourCycleExpansion

private lemma c4_nonstar_eq
    [DecidablePred (fun J : Finset (Sym2 (Fin 4)) ↦ J.Nonempty ∧ ¬ isStarEdges J)] :
    (SimpleGraph.cycleGraph 4).edgeFinset.powerset.filter
      (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J) =
      ({{s(0, 1), s(2, 3)}, {s(0, 3), s(1, 2)},
        {s(0, 1), s(1, 2), s(2, 3)}, {s(1, 2), s(2, 3), s(0, 3)},
        {s(2, 3), s(0, 3), s(0, 1)}, {s(0, 3), s(0, 1), s(1, 2)},
        {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}} : Finset (Finset (Sym2 (Fin 4)))) := by
  have hiff : ∀ J ∈ (SimpleGraph.cycleGraph 4).edgeFinset.powerset,
      (J.Nonempty ∧ ¬ isStarEdges J) ↔ (J.Nonempty ∧ ¬ ∃ c : Fin 4, ∀ e ∈ J, c ∈ e) :=
    fun J _ ↦ by rw [isStarEdges_iff]; tauto
  rw [Finset.filter_congr hiff]
  decide

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma rootedOne_c4_p4_aux {U : Ω → Ω → ℝ} (hUs : ∀ x y, U x y = U y x)
    (x : Ω) (v₀ v₁ v₂ v₃ : Fin 4)
    (he : ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃)} : Finset (Sym2 (Fin 4))) ⊆
      (SimpleGraph.cycleGraph 4).edgeFinset)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    let J : Finset (Sym2 (Fin 4)) := {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃)}
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 4)))
    let _ : DecidableRel F.Adj := Classical.decRel _
    (∑ v : Fin 4, rootedOneDensity μ F U v x) =
      2 * (kernelOp μ U (kernelOp μ U (kernelOp μ U (fun _ ↦ 1))) x +
        kernelOp μ U (fun _ ↦ 1) x * kernelOp μ U (kernelOp μ U (fun _ ↦ 1)) x) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  intro J F _
  have hcard : ({v₀, v₁, v₂, v₃} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]; rfl
  have he12 : s(v₀, v₁) ≠ s(v₁, v₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩; exacts [h01 h1, h02 h2]
  have he13 : s(v₀, v₁) ≠ s(v₂, v₃) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [h02 h1, h03 h1]
  have he23 : s(v₁, v₂) ≠ s(v₂, v₃) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩; exacts [h12 h1, h13 h2]
  have heval : ∀ (w₀ w₁ w₂ w₃ : Fin 4) (h01' : w₀ ≠ w₁) (h02' : w₀ ≠ w₂) (h03' : w₀ ≠ w₃)
      (h12' : w₁ ≠ w₂) (h13' : w₁ ≠ w₃) (h23' : w₂ ≠ w₃) (G : (Fin 4 → Ω) → ℝ),
      (∫ y : {u : Fin 4 // u ≠ w₀} → Ω, G (fun u ↦ if h : u = w₀ then x else y ⟨u, h⟩)
        ∂(Measure.pi fun _ ↦ μ)) =
      ∑ a : Ω, ∑ b : Ω, ∑ c : Ω, μ.real {a} * μ.real {b} * μ.real {c} *
        G (fun u ↦ if u = w₀ then x else if u = w₁ then a else if u = w₂ then b else c) := by
    intro w₀ w₁ w₂ w₃ h01' h02' h03' h12' h13' h23' G
    rw [integral_fintype Integrable.of_finite]
    have huniv : ({w₀, w₁, w₂, w₃} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h01', h02', h03']),
        Finset.card_insert_of_notMem (by simp [h12', h13']),
        Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]; rfl
    have hmem : ∀ u : Fin 4, u = w₀ ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u ↦ by
      have : u ∈ ({w₀, w₁, w₂, w₃} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ u
      simpa using this
    let e : (Ω × Ω × Ω) ≃ ({u : Fin 4 // u ≠ w₀} → Ω) :=
      { toFun := fun q u ↦ if u.1 = w₁ then q.1 else if u.1 = w₂ then q.2.1 else q.2.2
        invFun := fun y ↦ (y ⟨w₁, h01'.symm⟩, y ⟨w₂, h02'.symm⟩, y ⟨w₃, h03'.symm⟩)
        left_inv := fun ⟨a, b, c⟩ ↦ by simp [h12'.symm, h13'.symm, h23'.symm]
        right_inv := fun y ↦ funext fun ⟨u, hu⟩ ↦ by
          rcases hmem u with rfl | rfl | rfl | rfl
          · exact absurd rfl hu
          · simp
          · simp [h12'.symm]
          · simp [h13'.symm, h23'.symm] }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    have hpi : (Measure.pi fun _ : {u : Fin 4 // u ≠ w₀} ↦ μ).real {e (a, b, c)} =
        μ.real {a} * μ.real {b} * μ.real {c} := by
      rw [pi_real_singleton_c μ]
      have hset : (Finset.univ : Finset {u : Fin 4 // u ≠ w₀}) =
          {⟨w₁, h01'.symm⟩, ⟨w₂, h02'.symm⟩, ⟨w₃, h03'.symm⟩} := by
        ext ⟨u, hu⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, true_iff]
        rcases hmem u with rfl | rfl | rfl | rfl
        · exact absurd rfl hu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rw [hset, Finset.prod_insert (by simp [Subtype.ext_iff, h12', h13']),
        Finset.prod_insert (by simp [Subtype.ext_iff, h23']), Finset.prod_singleton]
      simp [e, h12'.symm, h13'.symm, h23'.symm, mul_assoc]
    have hfn : (fun u : Fin 4 ↦ if h : u = w₀ then x else e (a, b, c) ⟨u, h⟩) =
        fun u ↦ if u = w₀ then x else if u = w₁ then a else if u = w₂ then b else c :=
      funext fun u ↦ by by_cases h : u = w₀ <;> simp [h, e]
    rw [smul_eq_mul, hpi, hfn]
  let GJ : (Fin 4 → Ω) → ℝ := fun z ↦ ∏ e ∈ J, kernelEdgeFactor U z e
  have h0 : rootedOneDensity μ F U v₀ x =
      kernelOp μ U (kernelOp μ U (kernelOp μ U (fun _ ↦ 1))) x := by
    rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset he,
      heval v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 GJ, ← sum3_p4_end_eq μ U x]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
    dsimp only [GJ, J]
    rw [Finset.prod_insert (by simp [he12, he13]), Finset.prod_insert (by simp [he23]),
      Finset.prod_singleton]
    simp [kernelEdgeFactor_mk_of_symm hUs, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm,
      h23.symm]; ring
  have h3 : rootedOneDensity μ F U v₃ x =
      kernelOp μ U (kernelOp μ U (kernelOp μ U (fun _ ↦ 1))) x := by
    rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset he,
      heval v₃ v₂ v₁ v₀ h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm GJ,
      ← sum3_p4_end_eq μ U x]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
    dsimp only [GJ, J]
    rw [Finset.prod_insert (by simp [he12, he13]), Finset.prod_insert (by simp [he23]),
      Finset.prod_singleton]
    simp [kernelEdgeFactor_mk_of_symm hUs, h01, h02, h03, h12, h13, h23, hUs]; ring
  have h1 : rootedOneDensity μ F U v₁ x =
      kernelOp μ U (fun _ ↦ 1) x * kernelOp μ U (kernelOp μ U (fun _ ↦ 1)) x := by
    rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset he,
      heval v₁ v₀ v₂ v₃ h01.symm h12 h13 h02 h03 h23 GJ, ← sum3_p4_mid_eq μ U x]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
    dsimp only [GJ, J]
    rw [Finset.prod_insert (by simp [he12, he13]), Finset.prod_insert (by simp [he23]),
      Finset.prod_singleton]
    simp [kernelEdgeFactor_mk_of_symm hUs, h01, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
      hUs]; ring
  have h2 : rootedOneDensity μ F U v₂ x =
      kernelOp μ U (fun _ ↦ 1) x * kernelOp μ U (kernelOp μ U (fun _ ↦ 1)) x := by
    rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset he,
      heval v₂ v₃ v₁ v₀ h23 h12.symm h02.symm h13.symm h03.symm h01.symm GJ,
      ← sum3_p4_mid_eq μ U x]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_
    dsimp only [GJ, J]
    rw [Finset.prod_insert (by simp [he12, he13]), Finset.prod_insert (by simp [he23]),
      Finset.prod_singleton]
    simp [kernelEdgeFactor_mk_of_symm hUs, h01, h02, h03, h12, h13, h23.symm, hUs]; ring
  rw [← hcard, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, h0, h1, h2, h3]; ring

private lemma rootedOne_c4_matching {U : Ω → Ω → ℝ} (hUs : ∀ x y, U x y = U y x)
    {J : Finset (Sym2 (Fin 4))}
    (hJ : J = {s(0, 1), s(2, 3)} ∨ J = {s(0, 3), s(1, 2)}) (x : Ω) :
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 4)))
    let _ : DecidableRel F.Adj := Classical.decRel _
    (∑ v : Fin 4, rootedOneDensity μ F U v x) =
      4 * (∫ y, kernelOp μ U (fun _ ↦ 1) y ∂μ) * kernelOp μ U (fun _ ↦ 1) x := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hsub : J ⊆ (SimpleGraph.cycleGraph 4).edgeFinset := by rcases hJ with rfl | rfl <;> decide
  have hval : ∀ v : Fin 4, (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 4)))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedOneDensity μ F U v x) =
      (∫ y, kernelOp μ U (fun _ ↦ 1) y ∂μ) * kernelOp μ U (fun _ ↦ 1) x := fun v ↦ by
    dsimp only
    rw [rootedOne_fin4_sum (dF := Classical.decRel _) μ _ U v x,
      edgeFinset_fromEdgeSet_subset hsub, ← sum3_match_eq μ U x]
    rcases hJ with rfl | rfl
    · simp_rw [Finset.prod_pair (by decide : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3)),
        kernelEdgeFactor_mk_of_symm hUs]
      fin_cases v
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp
      · rw [sum3_swap23, sum3_swap12]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [hUs a x]; ring
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
      · rw [sum3_swap23, sum3_swap12]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [hUs a x]; ring
    · simp_rw [Finset.prod_pair (by decide : (s(0, 3) : Sym2 (Fin 4)) ≠ s(1, 2)),
        kernelEdgeFactor_mk_of_symm hUs]
      fin_cases v
      · rw [sum3_swap23, sum3_swap12]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ by dsimp; rw [hUs c b]; ring
      · rw [sum3_swap23, sum3_swap12]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ by dsimp; rw [hUs c b, hUs a x]; ring
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [hUs a x]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma rootedOne_c4_full {U : Ω → Ω → ℝ} (hUs : ∀ x y, U x y = U y x) (x : Ω) :
    let J : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 4)))
    let _ : DecidableRel F.Adj := Classical.decRel _
    (∑ v : Fin 4, rootedOneDensity μ F U v x) = 4 * cycleFourOneRootDensity μ U x := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  intro J F instF
  have hsub : J ⊆ (SimpleGraph.cycleGraph 4).edgeFinset := by decide
  have hprod : ∀ z : Fin 4 → Ω, (∏ e ∈ J, kernelEdgeFactor U z e) =
      U (z 0) (z 1) * U (z 1) (z 2) * U (z 2) (z 3) * U (z 0) (z 3) := fun z ↦ by
    dsimp only [J]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [kernelEdgeFactor_mk_of_symm hUs]; ring
  have hval : ∀ v : Fin 4, @rootedOneDensity _ _ _ _ _ μ F instF U v x =
      cycleFourOneRootDensity μ U x := fun v ↦ by
    rw [rootedOne_fin4_sum (dF := instF) μ F U v x,
      edgeFinset_fromEdgeSet_subset hsub, ← sum3_c4_eq μ hUs x]
    simp_rw [hprod]
    fin_cases v
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun c _ ↦ by dsimp; rw [hUs x c]
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by dsimp; rw [hUs c b]; ring
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [hUs b a]; ring
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [hUs a x]; ring
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- Explicit averaged one-root expansion for `C_4`:
`R_{C_4} = 2 p^3 (a + μ_1) + p^2 (a^2 + 2 T a + A_2) + ℰ_1`. -/
theorem avgRootedOneDensity_cycleFour_eq (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x)
    (p : ℝ) (x : Ω) :
    let U := fun a b ↦ W a b - p
    let a := kernelOp μ U (fun _ ↦ 1)
    avgRootedOneDensity μ (SimpleGraph.cycleGraph 4) W p x =
      2 * p ^ 3 * (a x + ∫ y, a y ∂μ) +
        p ^ 2 * (a x ^ 2 + 2 * kernelOp μ U a x + ∫ y, a y ^ 2 ∂μ) +
        cycleFourRemOne μ W p x := by
  classical
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  intro U a
  have hUs : ∀ u v, U u v = U v u := fun u v ↦ by simp [U, hWs u v]
  have hH : (SimpleGraph.cycleGraph 4).edgeFinset.Nonempty := by decide
  have hid := star_one_root_identity μ (SimpleGraph.cycleGraph 4) hH W hWs p x
  dsimp only at hid
  rw [cycleFour_edgeFinset_card, Fintype.card_fin, starDegreePoly_def, cycleFour_edgeFinset_card]
    at hid
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    starCount_cycleFour_two, starCount_cycleFour_of_three_le (by decide : 3 ≤ 3),
    starCount_cycleFour_of_three_le (by decide : 3 ≤ 4), c4_nonstar_eq] at hid
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hid
  have hm1 := rootedOne_c4_matching μ hUs (Or.inl rfl) x
  have hm2 := rootedOne_c4_matching μ hUs (Or.inr rfl) x
  have hp1 := rootedOne_c4_p4_aux μ hUs x 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hp2 := rootedOne_c4_p4_aux μ hUs x 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hp3 := rootedOne_c4_p4_aux μ hUs x 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hp4 := rootedOne_c4_p4_aux μ hUs x 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hcf := rootedOne_c4_full μ hUs x
  have heq2 : ({s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) =
      {s(1, 2), s(2, 3), s(0, 3)} := by decide
  have heq3 : ({s(2, 3), s(3, 0), s(0, 1)} : Finset (Sym2 (Fin 4))) =
      {s(2, 3), s(0, 3), s(0, 1)} := by decide
  have heq4 : ({s(3, 0), s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) =
      {s(0, 3), s(0, 1), s(1, 2)} := by decide
  dsimp only at hm1 hm2 hp1 hp2 hp3 hp4 hcf
  rw [heq2] at hp2; rw [heq3] at hp3; rw [heq4] at hp4
  rw [hm1, hm2, hp1, hp2, hp3, hp4, hcf] at hid
  have hc2 : ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2 := by decide
  have hc2' : ({s(0, 3), s(1, 2)} : Finset (Sym2 (Fin 4))).card = 2 := by decide
  have hc3a : ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hc3b : ({s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hc3c : ({s(2, 3), s(0, 3), s(0, 1)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hc3d : ({s(0, 3), s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hc4 : ({s(0, 1), s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))).card = 4 := by decide
  rw [hc2, hc2', hc3a, hc3b, hc3c, hc3d, hc4] at hid
  rw [cycleFourRemOne_def]
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, Nat.reduceSub, pow_one, pow_zero,
    one_mul] at hid
  linarith

/-- Explicit `L¹` bound for the `C_4` one-root remainder:
`‖ℰ_1‖_1 ≤ (8 p^2 + 64 p) d^2 + 8 K_G d^{3/2}`. -/
theorem integral_abs_cycleFourRemOne_le {W : Ω → Ω → ℝ} (hWs : ∀ x y, W x y = W y x)
    (hW01 : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let d := kernelCutNorm μ (fun x y ↦ W x y - p)
    ∫ x, |cycleFourRemOne μ W p x| ∂μ ≤
      (8 * p ^ 2 + 64 * p) * d ^ 2 + 8 * grothendieckConst * d ^ (3 / 2 : ℝ) := by
  intro d
  have hp0 : 0 < p := hp.1
  let U : Ω → Ω → ℝ := fun x y ↦ W x y - p
  let a : Ω → ℝ := kernelOp μ U (fun _ ↦ 1)
  have hUs : ∀ x y, U x y = U y x := fun x y ↦ by simp [U, hWs x y]
  have hUb : ∀ x y, |U x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  have ⟨_, ha1, hμ1, _, _⟩ := abasic_bounds μ hW01 hp
  have hpt : ∀ x, |cycleFourRemOne μ W p x| ≤
      2 * p ^ 2 * (|∫ y, a y ∂μ| * |a x|) +
        2 * p * (|kernelOp μ U (kernelOp μ U a) x| + |a x| * |kernelOp μ U a x|) +
        cycleFourOneRootDensity μ U x := fun x ↦ by
    rw [cycleFourRemOne_def]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * p ^ 2), mul_assoc]
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * p)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (by positivity)
      rw [abs_mul]
    · rw [abs_of_nonneg (cycleFourOneRootDensity_nonneg μ U x)]
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_cycleFourOneRootDensity_eq_tracePowFour μ hUs] at hint
  have h1 : |∫ y, a y ∂μ| * ∫ x, |a x| ∂μ ≤ 4 * d ^ 2 := by
    calc |∫ y, a y ∂μ| * ∫ x, |a x| ∂μ ≤ d * (4 * d) :=
          mul_le_mul hμ1 ha1 (integral_nonneg fun _ ↦ abs_nonneg _) (kernelCutNorm_nonneg μ U)
      _ = 4 * d ^ 2 := by ring
  have h2 : ∫ x, |kernelOp μ U (kernelOp μ U a) x| ∂μ ≤ 16 * d ^ 2 := by
    have _hnon : Nonempty Ω := by
      by_contra h; rw [not_nonempty_iff] at h
      have hu : μ Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.mpr h] at hu
    have heq : ∀ x, kernelOp μ U (kernelOp μ U a) x =
        kernelOp μ (kernelComp μ U (kernelComp μ U U)) (fun _ ↦ 1) x := fun x ↦ by
      rw [kernelOp_kernelComp]; congr 1; funext y; rw [kernelOp_kernelComp]
    simp_rw [heq]
    simpa [show (⨆ _x : Ω, |(1 : ℝ)|) = 1 by simp [ciSup_const]] using
      integral_abs_kernelOp_cube_le μ hUb (fun _ ↦ 1)
  have h3 : ∫ x, |a x| * |kernelOp μ U a x| ∂μ ≤ 16 * d ^ 2 := by
    have hpt3 : ∀ x, |a x| * |kernelOp μ U a x| ≤ |a x| * (∫ y, |a y| ∂μ) := fun x ↦
      mul_le_mul_of_nonneg_left (abs_kernelOp_le_integral_abs μ hUb a x) (abs_nonneg _)
    calc ∫ x, |a x| * |kernelOp μ U a x| ∂μ
        ≤ ∫ x, |a x| * (∫ y, |a y| ∂μ) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt3
      _ = (∫ x, |a x| ∂μ) ^ 2 := by rw [integral_mul_const, sq]
      _ ≤ (4 * d) ^ 2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) ha1 2
      _ = 16 * d ^ 2 := by ring
  have h4 : tracePowFour μ U ≤ 8 * grothendieckConst * d ^ (3 / 2 : ℝ) :=
    (lemma_fourthtrace μ U hUs hUb).2
  nlinarith [hp.1, sq_nonneg p]

end FourCycleExpansion

/-- Absolute cut-norm bound `‖ℰ_2‖_□ ≤ C (d^{3/2} + ‖a‖_1)` for `C_4`. -/
theorem kernelCutNorm_cycleFourRemTwo_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        let U := fun a b ↦ W a b - p
        kernelCutNorm μ (cycleFourRemTwo μ W p) ≤
          C * ((kernelCutNorm μ U) ^ (3 / 2 : ℝ) + ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ) := by
  refine ⟨16 * max nonstarConst 1, by positivity, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  let U : Ω → Ω → ℝ := fun a b ↦ W a b - p
  have hUs : ∀ x y, U x y = U y x := fun x y ↦ by simp [U, hWs x y]
  have hUb : ∀ x y, |U x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  have hH : (SimpleGraph.cycleGraph 4).edgeFinset.Nonempty := by decide
  have htwo := star_two_root_identity μ (SimpleGraph.cycleGraph 4) hH hp W hWs hW01
    (mul_nonneg nonstarConst_pos.le (Real.rpow_nonneg (kernelCutNorm_nonneg μ U) _))
    (fun F _ hFle hFne hFns v w hvw ↦
      (lemma_nonstar μ F (cycleFour_cliqueFree_three.anti hFle) hFne hFns U hUs hUb).2.2.1 v w hvw)
  dsimp only at htwo
  rw [cycleFour_edgeFinset_card, Fintype.card_fin, twoStarRatio_cycleFour] at htwo
  have hE : (fun x y ↦ (12 : ℝ) * cycleFourRemTwo μ W p x y) =
      fun x y ↦ ((4 * (4 - 1) : ℕ) : ℝ) *
          avgRootedTwoDensity μ (SimpleGraph.cycleGraph 4) W p x y -
        2 * (4 : ℝ) * p ^ (4 - 1) * (U x y + p⁻¹ * kernelComp μ U U x y) :=
    funext fun x ↦ funext fun y ↦ by
      rw [cycleFourRemTwo_def]; have hp0 : p ≠ 0 := hp.1.ne'; norm_num; field_simp; ring
  have h12 : (12 : ℝ) * kernelCutNorm μ (cycleFourRemTwo μ W p) ≤
      12 * 16 * (nonstarConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) +
        ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ) := by
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12), ← kernelCutNorm_smul, hE]
    simpa [U] using htwo
  have hle : nonstarConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) +
      ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ ≤
      max nonstarConst 1 * ((kernelCutNorm μ U) ^ (3 / 2 : ℝ) +
        ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left nonstarConst 1)
      (Real.rpow_nonneg (kernelCutNorm_nonneg μ U) (3 / 2 : ℝ))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right nonstarConst 1)
      (integral_nonneg (μ := μ) fun x ↦ abs_nonneg (kernelOp μ U (fun _ ↦ 1) x))
    linarith
  nlinarith

/-- Local recovery inequality `d ≤ C_p (ξ + d^{3/2})` for `C_4`. -/
theorem cycleFour_local {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ W x y - p) ≤
          C_p * (hereditaryDefect μ (SimpleGraph.cycleGraph 4) W p +
            (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨_, _, hloc⟩ := proposition_local (SimpleGraph.cycleGraph 4) (by decide)
    cycleFour_cliqueFree_three
  obtain ⟨L, hL1, _, hbd⟩ := hloc hp
  exact ⟨L, by linarith, hbd⟩

section FiveCycleExpansion

/-- Explicit degree polynomial `Φ_{C_5}(t) = 5 p^3 t (2 p + t)` for `C_5`. -/
def cycleFiveDegPoly (p t : ℝ) : ℝ := 5 * p ^ 3 * t * (2 * p + t)

/-- Unfolding lemma for `cycleFiveDegPoly`. -/
theorem cycleFiveDegPoly_def (p t : ℝ) :
    cycleFiveDegPoly p t = 5 * p ^ 3 * t * (2 * p + t) := by rfl

/-- `starDegreePoly (cycleGraph 5) p t = 5 p^3 t (2 p + t)`. -/
theorem starDegreePoly_cycleFive_eq (p t : ℝ) :
    starDegreePoly (SimpleGraph.cycleGraph 5) p t = cycleFiveDegPoly p t := by
  rw [starDegreePoly_def, cycleFive_edgeFinset_card, cycleFiveDegPoly_def]
  have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, starCount_cycleFive_two,
    starCount_cycleFive_of_three_le (by decide : 3 ≤ 3),
    starCount_cycleFive_of_three_le (by decide : 3 ≤ 4),
    starCount_cycleFive_of_three_le (by decide : 3 ≤ 5)]
  norm_num; ring

/-- Coercivity `5 p^4 t^2 ≤ t Φ_{C_5}(t)` for `p > 0` and `t ≥ -p`. -/
theorem cycleFiveDegPoly_coercive {p t : ℝ} (hp : 0 < p) (ht : -p ≤ t) :
    5 * p ^ 4 * t ^ 2 ≤ t * cycleFiveDegPoly p t := by
  rw [cycleFiveDegPoly_def]
  have hdiff : t * (5 * p ^ 3 * t * (2 * p + t)) - 5 * p ^ 4 * t ^ 2 =
      5 * p ^ 3 * t ^ 2 * (p + t) := by ring
  have hnn : 0 ≤ 5 * p ^ 3 * t ^ 2 * (p + t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hp.le 3)) (sq_nonneg t))
      (by linarith)
  linarith

section FiveCycleDefs

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Explicit one-root remainder `ℱ_1` in `R_{C_5} = p^4(2a+3μ_1) + p^3(a^2+2Ta+2A_2) + ℱ_1`. -/
noncomputable def cycleFiveRemOne (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) : ℝ :=
  let U := fun a b ↦ W a b - p
  let a := kernelOp μ U (fun _ ↦ 1)
  avgRootedOneDensity μ (SimpleGraph.cycleGraph 5) W p x -
    p ^ 4 * (2 * a x + 3 * ∫ y, a y ∂μ) -
    p ^ 3 * (a x ^ 2 + 2 * kernelOp μ U a x + 2 * ∫ y, a y ^ 2 ∂μ)

/-- Unfolding lemma for `cycleFiveRemOne`. -/
theorem cycleFiveRemOne_def (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) :
    cycleFiveRemOne μ W p x =
      let U := fun a b ↦ W a b - p
      let a := kernelOp μ U (fun _ ↦ 1)
      avgRootedOneDensity μ (SimpleGraph.cycleGraph 5) W p x -
        p ^ 4 * (2 * a x + 3 * ∫ y, a y ∂μ) -
        p ^ 3 * (a x ^ 2 + 2 * kernelOp μ U a x + 2 * ∫ y, a y ^ 2 ∂μ) := by rfl

/-- Explicit two-root remainder `ℱ_2 = M_{C_5} - (1/2) p^4 U - (1/2) p^3 U^2` for `C_5`. -/
noncomputable def cycleFiveRemTwo (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) : ℝ :=
  let U := fun a b ↦ W a b - p
  avgRootedTwoDensity μ (SimpleGraph.cycleGraph 5) W p x y -
    (1 / 2 : ℝ) * p ^ 4 * U x y - (1 / 2 : ℝ) * p ^ 3 * kernelComp μ U U x y

/-- Unfolding lemma for `cycleFiveRemTwo`. -/
theorem cycleFiveRemTwo_def (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) :
    cycleFiveRemTwo μ W p x y =
      let U := fun a b ↦ W a b - p
      avgRootedTwoDensity μ (SimpleGraph.cycleGraph 5) W p x y -
        (1 / 2 : ℝ) * p ^ 4 * U x y - (1 / 2 : ℝ) * p ^ 3 * kernelComp μ U U x y := by rfl

/-- Explicit averaged one-root expansion for `C_5`:
`R_{C_5} = p^4 (2 a + 3 μ_1) + p^3 (a^2 + 2 T a + 2 A_2) + ℱ_1`. -/
theorem avgRootedOneDensity_cycleFive_eq (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) :
    let U := fun a b ↦ W a b - p
    let a := kernelOp μ U (fun _ ↦ 1)
    avgRootedOneDensity μ (SimpleGraph.cycleGraph 5) W p x =
      p ^ 4 * (2 * a x + 3 * ∫ y, a y ∂μ) +
        p ^ 3 * (a x ^ 2 + 2 * kernelOp μ U a x + 2 * ∫ y, a y ^ 2 ∂μ) +
        cycleFiveRemOne μ W p x := by
  dsimp only; rw [cycleFiveRemOne_def]; ring

/-- Explicit averaged two-root expansion for `C_5`:
`M_{C_5} = (1/2) p^4 U + (1/2) p^3 U^2 + ℱ_2`. -/
theorem avgRootedTwoDensity_cycleFive_eq (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) :
    let U := fun a b ↦ W a b - p
    avgRootedTwoDensity μ (SimpleGraph.cycleGraph 5) W p x y =
      (1 / 2 : ℝ) * p ^ 4 * U x y + (1 / 2 : ℝ) * p ^ 3 * kernelComp μ U U x y +
        cycleFiveRemTwo μ W p x y := by
  dsimp only; rw [cycleFiveRemTwo_def]; ring

end FiveCycleDefs

private lemma not_hasInducedC4_sub_c5 {F : SimpleGraph (Fin 5)}
    (hFle : F ≤ SimpleGraph.cycleGraph 5) : ¬ HasInducedC4 F := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda, _, _⟩
  refine cycleFive_cycleFour_free ⟨⟨![a, b, c, d], fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;> dsimp <;>
      first | exact hFle eab | exact hFle eab.symm | exact hFle ebc | exact hFle ebc.symm
            | exact hFle ecd | exact hFle ecd.symm | exact hFle eda | exact hFle eda.symm⟩,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp at hij <;>
        first | exact absurd hij hab | exact absurd hij.symm hab
              | exact absurd hij hac | exact absurd hij.symm hac
              | exact absurd hij had | exact absurd hij.symm had
              | exact absurd hij hbc | exact absurd hij.symm hbc
              | exact absurd hij hbd | exact absurd hij.symm hbd
              | exact absurd hij hcd | exact absurd hij.symm hcd⟩

/-- Every nonempty nonstar spanning subgraph of `C_5` contains an induced `P_4` or `2K_2`. -/
theorem cycleFive_nonstar_hasInduced_P4_or_twoK2 {F : SimpleGraph (Fin 5)} [DecidableRel F.Adj]
    (hFle : F ≤ SimpleGraph.cycleGraph 5) (hFne : F.edgeFinset.Nonempty)
    (hFns : ¬ IsStarWithIsolated F) :
    HasInducedP4 F ∨ HasInducedTwoK2 F := by
  have hex : ∃ u v : Fin 5, F.Adj u v := by
    obtain ⟨⟨u, v⟩, he⟩ := hFne; exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he⟩
  exact exists_induced_P4_twoK2_of_cliqueFree_three (cycleFive_cliqueFree_three.anti hFle) hex hFns
    (not_hasInducedC4_sub_c5 hFle)

/-- Absolute quadratic `L¹` bound `‖ℱ_1‖_1 ≤ C d^2` for the `C_5` one-root remainder. -/
theorem integral_abs_cycleFiveRemOne_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        ∫ x, |cycleFiveRemOne μ W p x| ∂μ ≤ C * (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2 := by
  classical
  refine ⟨512, by norm_num, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  let U : Ω → Ω → ℝ := fun a b ↦ W a b - p
  have hUs : ∀ x y, U x y = U y x := fun x y ↦ by simp [U, hWs x y]
  have hUb : ∀ x y, |U x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  have hH : (SimpleGraph.cycleGraph 5).edgeFinset.Nonempty := by decide
  let ns := (SimpleGraph.cycleGraph 5).edgeFinset.powerset.filter
    (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J)
  have hF1eq : ∀ x, (5 : ℝ) * cycleFiveRemOne μ W p x =
      ∑ J ∈ ns, p ^ (5 - J.card) *
        let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 5)))
        let _ : DecidableRel F.Adj := Classical.decRel _
        ∑ v : Fin 5, rootedOneDensity μ F U v x := fun x ↦ by
    have hid := star_one_root_identity μ (SimpleGraph.cycleGraph 5) hH W hWs p x
    dsimp only at hid
    rw [cycleFive_edgeFinset_card, Fintype.card_fin, starDegreePoly_cycleFive_eq,
      cycleFiveDegPoly_def] at hid
    have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, starCount_cycleFive_two,
      starCount_cycleFive_of_three_le (by decide : 3 ≤ 3),
      starCount_cycleFive_of_three_le (by decide : 3 ≤ 4),
      starCount_cycleFive_of_three_le (by decide : 3 ≤ 5)] at hid
    rw [cycleFiveRemOne_def]
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, Nat.reduceSub, pow_one] at hid
    linarith
  have hcard : ns.card ≤ 2 ^ 5 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powerset, cycleFive_edgeFinset_card])
  have ht : ∀ J ∈ ns, ∀ v : Fin 5, ∫ x, |let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 5)))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedOneDensity μ F U v x| ∂μ ≤ 16 * (kernelCutNorm μ U) ^ 2 := fun J hJ v ↦ by
    have hJF := Finset.mem_filter.mp hJ; have hJs := Finset.mem_powerset.mp hJF.1
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 5)))
    let _ : DecidableRel F.Adj := Classical.decRel _
    have hFle : F ≤ SimpleGraph.cycleGraph 5 := fromEdgeSet_le_of_subset hJs
    exact (lemma_nonstar μ F (cycleFive_cliqueFree_three.anti hFle)
      (by dsimp only [F]; rw [edgeFinset_fromEdgeSet_subset hJs]; exact hJF.2.1)
      ((isStarEdges_iff_isStarWithIsolated hJs hJF.2.1).not.mp hJF.2.2) U hUs hUb).2.2.2
      (not_hasInducedC4_sub_c5 hFle) |>.2.1 v
  have h5 : (5 : ℝ) * ∫ x, |cycleFiveRemOne μ W p x| ∂μ ≤
      5 * (512 * (kernelCutNorm μ U) ^ 2) := by
    have hl : (5 : ℝ) * ∫ x, |cycleFiveRemOne μ W p x| ∂μ =
        ∫ x, |(5 : ℝ) * cycleFiveRemOne μ W p x| ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)])
    rw [hl]; simp_rw [hF1eq]
    calc ∫ x, |∑ J ∈ ns, p ^ (5 - J.card) *
            let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 5)))
            let _ : DecidableRel F.Adj := Classical.decRel _
            ∑ v : Fin 5, rootedOneDensity μ F U v x| ∂μ
        ≤ ∑ J ∈ ns, p ^ (5 - J.card) * ∑ v : Fin 5,
            ∫ x, |let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 (Fin 5)))
              let _ : DecidableRel F.Adj := Classical.decRel _
              rootedOneDensity μ F U v x| ∂μ := by
          refine (integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
            Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_le_sum fun J _ ↦ ?_
          simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hp.1.le _), integral_const_mul]
          refine mul_le_mul_of_nonneg_left ((integral_mono Integrable.of_finite
            Integrable.of_finite fun _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (pow_nonneg hp.1.le _)
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      _ ≤ ∑ _J ∈ ns, 1 * (5 * (16 * (kernelCutNorm μ U) ^ 2)) := Finset.sum_le_sum fun J hJ ↦
          mul_le_mul (pow_le_one₀ hp.1.le hp.2.le)
            ((Finset.sum_le_sum fun v _ ↦ ht J hJ v).trans_eq (by simp))
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
      _ = (ns.card : ℝ) * (80 * (kernelCutNorm μ U) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (32 : ℝ) * (80 * (kernelCutNorm μ U) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 5 * (512 * (kernelCutNorm μ U) ^ 2) := by ring
  linarith

/-- Absolute quadratic cut-norm bound `‖ℱ_2‖_□ ≤ C (d^2 + ‖a‖_1)` for `C_5`. -/
theorem kernelCutNorm_cycleFiveRemTwo_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        let U := fun a b ↦ W a b - p
        kernelCutNorm μ (cycleFiveRemTwo μ W p) ≤
          C * ((kernelCutNorm μ U) ^ 2 + ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ) := by
  refine ⟨512, by norm_num, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  let U : Ω → Ω → ℝ := fun a b ↦ W a b - p
  have hUs : ∀ x y, U x y = U y x := fun x y ↦ by simp [U, hWs x y]
  have hUb : ∀ x y, |U x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  have hH : (SimpleGraph.cycleGraph 5).edgeFinset.Nonempty := by decide
  have htwo := star_two_root_identity μ (SimpleGraph.cycleGraph 5) hH hp W hWs hW01
    (by positivity : 0 ≤ 16 * (kernelCutNorm μ U) ^ 2)
    (fun F _ hFle hFne hFns v w hvw ↦
      (lemma_nonstar μ F (cycleFive_cliqueFree_three.anti hFle) hFne hFns U hUs hUb).2.2.2
        (not_hasInducedC4_sub_c5 hFle) |>.2.2 v w hvw)
  dsimp only at htwo
  rw [cycleFive_edgeFinset_card, Fintype.card_fin, twoStarRatio_cycleFive] at htwo
  have hE : (fun x y ↦ (20 : ℝ) * cycleFiveRemTwo μ W p x y) =
      fun x y ↦ ((5 * (5 - 1) : ℕ) : ℝ) *
          avgRootedTwoDensity μ (SimpleGraph.cycleGraph 5) W p x y -
        2 * (5 : ℝ) * p ^ (5 - 1) * (U x y + p⁻¹ * kernelComp μ U U x y) :=
    funext fun x ↦ funext fun y ↦ by
      rw [cycleFiveRemTwo_def]; have hp0 : p ≠ 0 := hp.1.ne'; norm_num; field_simp; ring
  have h20 : (20 : ℝ) * kernelCutNorm μ (cycleFiveRemTwo μ W p) ≤
      20 * 32 * (16 * (kernelCutNorm μ U) ^ 2 + ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ) := by
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), ← kernelCutNorm_smul, hE]
    simpa [U] using htwo
  have hnn : 0 ≤ ∫ x, |kernelOp μ U (fun _ ↦ 1) x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  nlinarith

/-- Quadratic local recovery inequality `d ≤ C_p (ξ + d^2)` for `C_5`. -/
theorem cycleFive_local {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ W x y - p) ≤
          C_p * (hereditaryDefect μ (SimpleGraph.cycleGraph 5) W p +
            (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) := by
  obtain ⟨c_H, hc_H, hrem⟩ := remark_girthfive (SimpleGraph.cycleGraph 5) (by decide)
    cycleFive_cliqueFree_three cycleFive_cycleFour_free
  refine ⟨c_H * p ^ (-(3 * ((SimpleGraph.cycleGraph 5).edgeFinset.card : ℤ))),
    mul_pos (by linarith) (zpow_pos hp.1 _), hrem hp⟩

end FiveCycleExpansion

end Papers.arxiv_2610_39317

end
