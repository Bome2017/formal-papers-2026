module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.LeftRightLim

/-!
# One-Dimensional Schanuel Integration

Formalization of one-dimensional Schanuel integrability, point jumps, the 1D Schanuel integral,
linearity, affine change-of-variables invariance, interval/ray/singleton evaluations, and
non-integrability witnesses (`arXiv:2607.07180`, Section 2, lines 125--156).

## Main declarations

- `IsIntegrable1D`, `pointJump`, `integral1D`.
- `IsIntegrable1D.const`, `IsIntegrable1D.add`, `IsIntegrable1D.const_mul`,
  `IsIntegrable1D.comp_affine`, `integral1D_add`, `integral1D_const_mul`,
  `integral1D_comp_affine`.
- `integral1D_indicator_singleton`, `integral1D_indicator_Ioo`, `integral1D_indicator_Icc`,
  `integral1D_indicator_Iio`, `integral1D_indicator_Ioi`, `integral1D_indicator_univ`.
- `not_isIntegrable1D_indicator_int_range`, `not_isIntegrable1D_sin`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 2,
lines 125--156): Definition 2.1 and 1D examples.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 1: One-Dimensional Schanuel Integration -/

section OneDimensional
/-- `f : ℝ → ℝ` is 1D Schanuel integrable if it has finitely many discontinuities,
finite left/right limits everywhere on `ℝ`, and finite limits at `+∞` and `-∞`. -/
def IsIntegrable1D (f : ℝ → ℝ) : Prop :=
  Set.Finite {x : ℝ | ¬ ContinuousAt f x} ∧
    (∀ x : ℝ, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ (∃ r, Tendsto f (𝓝[>] x) (𝓝 r))) ∧
    (∃ lPos, Tendsto f atTop (𝓝 lPos)) ∧ (∃ lNeg, Tendsto f atBot (𝓝 lNeg))
theorem isIntegrable1D_def (f : ℝ → ℝ) : IsIntegrable1D f =
    (Set.Finite {x : ℝ | ¬ ContinuousAt f x} ∧
      (∀ x : ℝ, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ (∃ r, Tendsto f (𝓝[>] x) (𝓝 r))) ∧
      (∃ lPos, Tendsto f atTop (𝓝 lPos)) ∧ (∃ lNeg, Tendsto f atBot (𝓝 lNeg))) := rfl
@[grind =] theorem isIntegrable1D_iff (f : ℝ → ℝ) : IsIntegrable1D f ↔
    Set.Finite {x : ℝ | ¬ ContinuousAt f x} ∧
      (∀ x : ℝ, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ (∃ r, Tendsto f (𝓝[>] x) (𝓝 r))) ∧
      (∃ lPos, Tendsto f atTop (𝓝 lPos)) ∧ (∃ lNeg, Tendsto f atBot (𝓝 lNeg)) := Iff.rfl
/-- Constructor helper for `IsIntegrable1D` when discontinuities lie in a `Finset`. -/
theorem isIntegrable1D_of_finite_discont {f : ℝ → ℝ} {S : Finset ℝ}
    (hcont : ∀ x ∉ S, ContinuousAt f x)
    (hlim : ∀ x : ℝ, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ (∃ r, Tendsto f (𝓝[>] x) (𝓝 r)))
    (hPos : ∃ lPos, Tendsto f atTop (𝓝 lPos)) (hNeg : ∃ lNeg, Tendsto f atBot (𝓝 lNeg)) :
    IsIntegrable1D f :=
  ⟨S.finite_toSet.subset fun x hx ↦ by_contra fun hxS ↦ hx (hcont x hxS), hlim, hPos, hNeg⟩
/-- Convergence to `Function.leftLim f x` along `𝓝[<] x` for 1D integrable functions. -/
theorem IsIntegrable1D.tendsto_leftLim {f : ℝ → ℝ} (hf : IsIntegrable1D f) (x : ℝ) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := tendsto_leftLim_of_tendsto (hf.2.1 x).1
/-- Convergence to `Function.rightLim f x` along `𝓝[>] x` for 1D integrable functions. -/
theorem IsIntegrable1D.tendsto_rightLim {f : ℝ → ℝ} (hf : IsIntegrable1D f) (x : ℝ) :
    Tendsto f (𝓝[>] x) (𝓝 (Function.rightLim f x)) := tendsto_rightLim_of_tendsto (hf.2.1 x).2
/-- Convergence to `limUnder atTop f` at `+∞` for 1D integrable functions. -/
theorem IsIntegrable1D.tendsto_atTop {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := tendsto_nhds_limUnder hf.2.2.1
/-- Convergence to `limUnder atBot f` at `-∞` for 1D integrable functions. -/
theorem IsIntegrable1D.tendsto_atBot {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    Tendsto f atBot (𝓝 (limUnder atBot f)) := tendsto_nhds_limUnder hf.2.2.2
/-- Local point jump `f x - (1/2) * f(x-) - (1/2) * f(x+)` in the 1D Schanuel integral. -/
noncomputable def pointJump (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (1 / 2 : ℝ) * Function.leftLim f x - (1 / 2 : ℝ) * Function.rightLim f x
theorem pointJump_def (f : ℝ → ℝ) (x : ℝ) : pointJump f x =
    f x - (1 / 2 : ℝ) * Function.leftLim f x - (1 / 2 : ℝ) * Function.rightLim f x := rfl
/-- At every point of continuity, the point jump vanishes. -/
theorem pointJump_eq_zero_of_continuousAt {f : ℝ → ℝ} {x : ℝ} (h : ContinuousAt f x) :
    pointJump f x = 0 := by
  rw [pointJump_def, h.continuousWithinAt.leftLim_eq, h.continuousWithinAt.rightLim_eq]; ring
/-- A 1D Schanuel integrable function has finitely many nonzero point jumps. -/
theorem IsIntegrable1D.finite_support_pointJump {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    (Function.support (pointJump f)).Finite :=
  hf.1.subset fun _ hx hcont ↦ hx (pointJump_eq_zero_of_continuousAt hcont)
/-- The 1D Schanuel integral of `f : ℝ → ℝ`. -/
noncomputable def integral1D (f : ℝ → ℝ) : ℝ :=
  (∑ᶠ x : ℝ, pointJump f x) - (1 / 2 : ℝ) * limUnder atTop f - (1 / 2 : ℝ) * limUnder atBot f
theorem integral1D_def (f : ℝ → ℝ) : integral1D f =
    (∑ᶠ x : ℝ, pointJump f x) - (1 / 2 : ℝ) * limUnder atTop f - (1 / 2 : ℝ) * limUnder atBot f :=
  rfl
/-- Reduction of `integral1D` to a finite sum over a `Finset` containing all discontinuities. -/
theorem integral1D_eq_sum_finset {f : ℝ → ℝ} {S : Finset ℝ}
    (hS : {x : ℝ | ¬ ContinuousAt f x} ⊆ (S : Set ℝ)) : integral1D f =
      (∑ x ∈ S, pointJump f x) - (1 / 2 : ℝ) * limUnder atTop f -
        (1 / 2 : ℝ) * limUnder atBot f := by
  rw [integral1D_def, finsum_eq_sum_of_support_subset _ fun x hx ↦
    hS fun hc ↦ hx (pointJump_eq_zero_of_continuousAt hc)]
/-- Constant functions are 1D Schanuel integrable. -/
theorem IsIntegrable1D.const (c : ℝ) : IsIntegrable1D (fun _ : ℝ ↦ c) :=
  ⟨Set.finite_empty.subset fun _ h ↦ h continuousAt_const,
    fun _ ↦ ⟨⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩⟩,
    ⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩⟩
/-- The 1D Schanuel integral of a constant function `c` is `-c`. -/
@[simp] theorem integral1D_const (c : ℝ) : integral1D (fun _ : ℝ ↦ c) = -c := by
  rw [integral1D_def, finsum_eq_zero_of_forall_eq_zero fun _ ↦ pointJump_eq_zero_of_continuousAt
    continuousAt_const, (tendsto_const_nhds (x := c)).limUnder_eq,
    (tendsto_const_nhds (x := c)).limUnder_eq]; ring
/-- The zero function is 1D Schanuel integrable. -/
@[simp] theorem isIntegrable1D_zero : IsIntegrable1D (0 : ℝ → ℝ) := IsIntegrable1D.const 0
/-- The 1D Schanuel integral of `0` is `0`. -/
@[simp, grind =] theorem integral1D_zero : integral1D (0 : ℝ → ℝ) = 0 := by
  rw [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, integral1D_const, neg_zero]
/-- Sum of two 1D Schanuel integrable functions is 1D Schanuel integrable. -/
theorem IsIntegrable1D.add {f g : ℝ → ℝ} (hf : IsIntegrable1D f) (hg : IsIntegrable1D g) :
    IsIntegrable1D (fun x ↦ f x + g x) :=
  ⟨(hf.1.union hg.1).subset fun x hx ↦ by_contra fun hm ↦ by
    simp only [Set.mem_union, not_or, not_not, Set.mem_ofPred_eq] at hm; exact hx (hm.1.add hm.2),
    fun x ↦ ⟨⟨_, (hf.tendsto_leftLim x).add (hg.tendsto_leftLim x)⟩,
      ⟨_, (hf.tendsto_rightLim x).add (hg.tendsto_rightLim x)⟩⟩,
    ⟨_, hf.tendsto_atTop.add hg.tendsto_atTop⟩, ⟨_, hf.tendsto_atBot.add hg.tendsto_atBot⟩⟩
/-- Additivity of the 1D Schanuel integral. -/
theorem integral1D_add {f g : ℝ → ℝ} (hf : IsIntegrable1D f) (hg : IsIntegrable1D g) :
    integral1D (fun x ↦ f x + g x) = integral1D f + integral1D g := by
  rw [integral1D_def, integral1D_def, integral1D_def, show pointJump (fun x ↦ f x + g x) = fun x ↦
      pointJump f x + pointJump g x from funext fun x ↦ by
    rw [pointJump_def, pointJump_def, pointJump_def,
      leftLim_eq_of_tendsto ((hf.tendsto_leftLim x).add (hg.tendsto_leftLim x)),
      rightLim_eq_of_tendsto ((hf.tendsto_rightLim x).add (hg.tendsto_rightLim x))]; ring,
    finsum_add_distrib hf.finite_support_pointJump hg.finite_support_pointJump,
    (hf.tendsto_atTop.add hg.tendsto_atTop).limUnder_eq,
    (hf.tendsto_atBot.add hg.tendsto_atBot).limUnder_eq]; ring
/-- Scalar multiple of a 1D Schanuel integrable function is 1D Schanuel integrable. -/
theorem IsIntegrable1D.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : IsIntegrable1D f) :
    IsIntegrable1D (fun x ↦ c * f x) :=
  ⟨hf.1.subset fun _ hx hc ↦ hx (continuousAt_const.mul hc),
    fun x ↦ ⟨⟨_, (hf.tendsto_leftLim x).const_mul c⟩, ⟨_, (hf.tendsto_rightLim x).const_mul c⟩⟩,
    ⟨_, hf.tendsto_atTop.const_mul c⟩, ⟨_, hf.tendsto_atBot.const_mul c⟩⟩
/-- Homogeneity of the 1D Schanuel integral. -/
theorem integral1D_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    integral1D (fun x ↦ c * f x) = c * integral1D f := by
  rw [integral1D_def, integral1D_def, show pointJump (fun x ↦ c * f x) = fun x ↦ c * pointJump f x
      from funext fun x ↦ by rw [pointJump_def, pointJump_def,
    leftLim_eq_of_tendsto ((hf.tendsto_leftLim x).const_mul c),
    rightLim_eq_of_tendsto ((hf.tendsto_rightLim x).const_mul c)]; ring,
    show (∑ᶠ x : ℝ, c * pointJump f x) = c * ∑ᶠ x : ℝ, pointJump f x from by
      simpa [smul_eq_mul] using (smul_finsum c (f := pointJump f)).symm,
    (hf.tendsto_atTop.const_mul c).limUnder_eq, (hf.tendsto_atBot.const_mul c).limUnder_eq]; ring
/-- Negation of a 1D Schanuel integrable function is 1D Schanuel integrable. -/
theorem IsIntegrable1D.neg {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    IsIntegrable1D (fun x ↦ -f x) := by simpa using hf.const_mul (-1)
/-- Negation pulls out of the 1D Schanuel integral. -/
theorem integral1D_neg {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    integral1D (fun x ↦ -f x) = -integral1D f := by simpa using integral1D_const_mul (-1) hf
/-- Difference of two 1D Schanuel integrable functions is 1D Schanuel integrable. -/
theorem IsIntegrable1D.sub {f g : ℝ → ℝ} (hf : IsIntegrable1D f) (hg : IsIntegrable1D g) :
    IsIntegrable1D (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Additivity of the 1D Schanuel integral for differences. -/
theorem integral1D_sub {f g : ℝ → ℝ} (hf : IsIntegrable1D f) (hg : IsIntegrable1D g) :
    integral1D (fun x ↦ f x - g x) = integral1D f - integral1D g := by
  simpa [sub_eq_add_neg] using (integral1D_add hf hg.neg).trans (by rw [integral1D_neg hg])
/-- Finite sum of 1D Schanuel integrable functions is 1D Schanuel integrable. -/
theorem isIntegrable1D_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IsIntegrable1D (F i)) : IsIntegrable1D (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsIntegrable1D.const 0
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
/-- Linearity of the 1D Schanuel integral over finite sums. -/
theorem integral1D_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IsIntegrable1D (F i)) :
    integral1D (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, integral1D (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha,
      integral1D_add (hF a (Finset.mem_insert_self a s))
        (isIntegrable1D_finset_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-! #### Affine Invariance of `integral1D` -/
private noncomputable def affineHomeo (c : ℝ) (hc : c ≠ 0) (b : ℝ) : ℝ ≃ₜ ℝ where
  toFun t := c * t + b
  invFun y := (y - b) / c
  left_inv t := by dsimp; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hc]
  right_inv y := by dsimp; rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma map_eq_of_tendsto_homeo {F₁ F₂ : Filter ℝ} (φ : ℝ ≃ₜ ℝ)
    (h12 : Tendsto φ F₁ F₂) (h21 : Tendsto φ.symm F₂ F₁) : Filter.map φ F₁ = F₂ :=
  le_antisymm h12 <| calc F₂ = Filter.map (φ ∘ φ.symm) F₂ := by simp [Function.comp_def]
    _ = Filter.map φ (Filter.map φ.symm F₂) := (Filter.map_map).symm
    _ ≤ Filter.map φ F₁ := Filter.map_mono h21
private lemma affineHomeo_maps_pos {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    Filter.map (affineHomeo c hc.ne' b) atTop = atTop ∧
      Filter.map (affineHomeo c hc.ne' b) atBot = atBot ∧
      Filter.map (affineHomeo c hc.ne' b) (𝓝[<] x) = 𝓝[<] (affineHomeo c hc.ne' b x) ∧
      Filter.map (affineHomeo c hc.ne' b) (𝓝[>] x) = 𝓝[>] (affineHomeo c hc.ne' b x) := by
  let φ := affineHomeo c hc.ne' b
  have hInv : ∀ y, c * ((y - b) / c) + b = y := fun y ↦ by
    rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel]
  have hIio : φ '' Iio x = Iio (φ x) := by
    ext y
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ?_, fun hy ↦ ⟨(y - b) / c, (div_lt_iff₀' hc).mpr ?_, hInv y⟩⟩
    · have := mul_lt_mul_of_pos_left ht hc; change c * t + b < c * x + b; linarith
    · change y < c * x + b at hy; linarith
  have hIoi : φ '' Ioi x = Ioi (φ x) := by
    ext y
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ?_, fun hy ↦ ⟨(y - b) / c, (lt_div_iff₀' hc).mpr ?_, hInv y⟩⟩
    · have := mul_lt_mul_of_pos_left ht hc; change c * x + b < c * t + b; linarith
    · change c * x + b < y at hy; linarith
  exact ⟨map_eq_of_tendsto_homeo _ (tendsto_atTop_atTop.mpr fun M ↦ ⟨(M - b) / c, fun _ ht ↦ by
      change M ≤ c * _ + b; linarith [(div_le_iff₀' hc).mp ht]⟩) (tendsto_atTop_atTop.mpr fun M ↦
      ⟨c * M + b, fun _ hy ↦ by change M ≤ (_ - b) / c; rw [le_div_iff₀ hc]; linarith⟩),
    map_eq_of_tendsto_homeo _ (tendsto_atBot_atBot.mpr fun M ↦ ⟨(M - b) / c, fun _ ht ↦ by
      change c * _ + b ≤ M; linarith [(le_div_iff₀' hc).mp ht]⟩) (tendsto_atBot_atBot.mpr fun M ↦
      ⟨c * M + b, fun _ hy ↦ by change (_ - b) / c ≤ M; rw [div_le_iff₀ hc]; linarith⟩),
    by rw [φ.isEmbedding.map_nhdsWithin_eq, hIio], by rw [φ.isEmbedding.map_nhdsWithin_eq, hIoi]⟩
private lemma affineHomeo_maps_neg {c : ℝ} (hc : c < 0) (b x : ℝ) :
    Filter.map (affineHomeo c hc.ne b) atTop = atBot ∧
      Filter.map (affineHomeo c hc.ne b) atBot = atTop ∧
      Filter.map (affineHomeo c hc.ne b) (𝓝[<] x) = 𝓝[>] (affineHomeo c hc.ne b x) ∧
      Filter.map (affineHomeo c hc.ne b) (𝓝[>] x) = 𝓝[<] (affineHomeo c hc.ne b x) := by
  let φ := affineHomeo c hc.ne b
  have hInv : ∀ y, c * ((y - b) / c) + b = y := fun y ↦ by
    rw [mul_div_cancel₀ _ hc.ne, sub_add_cancel]
  have hIio : φ '' Iio x = Ioi (φ x) := by
    ext y; refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ?_, fun hy ↦ ⟨(y - b) / c,
      (div_lt_iff_of_neg' hc).mpr ?_, hInv y⟩⟩
    · have := mul_lt_mul_of_neg_left ht hc; change c * x + b < c * t + b; linarith
    · change c * x + b < y at hy; linarith
  have hIoi : φ '' Ioi x = Iio (φ x) := by
    ext y; refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ?_, fun hy ↦ ⟨(y - b) / c,
      (lt_div_iff_of_neg' hc).mpr ?_, hInv y⟩⟩
    · have := mul_lt_mul_of_neg_left ht hc; change c * t + b < c * x + b; linarith
    · change y < c * x + b at hy; linarith
  exact ⟨map_eq_of_tendsto_homeo _ (tendsto_atTop_atBot.mpr fun M ↦ ⟨(M - b) / c, fun _ ht ↦ by
      change c * _ + b ≤ M; linarith [(div_le_iff_of_neg' hc).mp ht]⟩)
      (tendsto_atBot_atTop.mpr fun M ↦ ⟨c * M + b, fun _ hy ↦ by
        change M ≤ (_ - b) / c; rw [le_div_iff_of_neg hc]; linarith⟩),
    map_eq_of_tendsto_homeo _ (tendsto_atBot_atTop.mpr fun M ↦ ⟨(M - b) / c, fun _ ht ↦ by
      change M ≤ c * _ + b; linarith [(le_div_iff_of_neg' hc).mp ht]⟩)
      (tendsto_atTop_atBot.mpr fun M ↦ ⟨c * M + b, fun _ hy ↦ by
        change (_ - b) / c ≤ M; rw [div_le_iff_of_neg hc]; linarith⟩),
    by rw [φ.isEmbedding.map_nhdsWithin_eq, hIio], by rw [φ.isEmbedding.map_nhdsWithin_eq, hIoi]⟩
private lemma tendsto_comp_iff_of_map_eq {F₁ F₂ : Filter ℝ} (φ : ℝ → ℝ)
    (hmap : Filter.map φ F₁ = F₂) (f : ℝ → ℝ) (y : ℝ) :
    Tendsto (fun t ↦ f (φ t)) F₁ (𝓝 y) ↔ Tendsto f F₂ (𝓝 y) := by
  rw [← hmap, Filter.tendsto_map'_iff]; rfl
private lemma limUnder_comp_of_map_eq {F₁ F₂ : Filter ℝ} [F₁.NeBot] [F₂.NeBot]
    (φ : ℝ → ℝ) (hmap : Filter.map φ F₁ = F₂) (f : ℝ → ℝ) :
    limUnder F₁ (fun t ↦ f (φ t)) = limUnder F₂ f := by
  by_cases h : ∃ y, Tendsto f F₂ (𝓝 y)
  · rcases h with ⟨y, hy⟩
    rw [((tendsto_comp_iff_of_map_eq φ hmap f y).mpr hy).limUnder_eq, hy.limUnder_eq]
  · rw [limUnder_of_not_tendsto (by simpa [tendsto_comp_iff_of_map_eq φ hmap] using h),
      limUnder_of_not_tendsto h]
private lemma leftLim_comp_lt {f φ : ℝ → ℝ} {x : ℝ} (h : Filter.map φ (𝓝[<] x) = 𝓝[<] (φ x)) :
    Function.leftLim (fun t ↦ f (φ t)) x = Function.leftLim f (φ x) := by
  by_cases hx : ∃ l, Tendsto f (𝓝[<] (φ x)) (𝓝 l)
  · rcases hx with ⟨l, hl⟩; rw [leftLim_eq_of_tendsto
      ((tendsto_comp_iff_of_map_eq φ h f l).mpr hl), leftLim_eq_of_tendsto hl]
  · rw [leftLim_eq_of_not_tendsto _ (by simpa [tendsto_comp_iff_of_map_eq φ h] using hx),
      leftLim_eq_of_not_tendsto _ hx]
private lemma rightLim_comp_gt {f φ : ℝ → ℝ} {x : ℝ} (h : Filter.map φ (𝓝[>] x) = 𝓝[>] (φ x)) :
    Function.rightLim (fun t ↦ f (φ t)) x = Function.rightLim f (φ x) := by
  by_cases hx : ∃ r, Tendsto f (𝓝[>] (φ x)) (𝓝 r)
  · rcases hx with ⟨r, hr⟩; rw [rightLim_eq_of_tendsto
      ((tendsto_comp_iff_of_map_eq φ h f r).mpr hr), rightLim_eq_of_tendsto hr]
  · rw [rightLim_eq_of_not_tendsto _ (by simpa [tendsto_comp_iff_of_map_eq φ h] using hx),
      rightLim_eq_of_not_tendsto _ hx]
private lemma leftLim_comp_gt {f φ : ℝ → ℝ} {x : ℝ} (h : Filter.map φ (𝓝[<] x) = 𝓝[>] (φ x)) :
    Function.leftLim (fun t ↦ f (φ t)) x = Function.rightLim f (φ x) := by
  by_cases hx : ∃ r, Tendsto f (𝓝[>] (φ x)) (𝓝 r)
  · rcases hx with ⟨r, hr⟩; rw [leftLim_eq_of_tendsto
      ((tendsto_comp_iff_of_map_eq φ h f r).mpr hr), rightLim_eq_of_tendsto hr]
  · rw [leftLim_eq_of_not_tendsto _ (by simpa [tendsto_comp_iff_of_map_eq φ h] using hx),
      rightLim_eq_of_not_tendsto _ hx]
private lemma rightLim_comp_lt {f φ : ℝ → ℝ} {x : ℝ} (h : Filter.map φ (𝓝[>] x) = 𝓝[<] (φ x)) :
    Function.rightLim (fun t ↦ f (φ t)) x = Function.leftLim f (φ x) := by
  by_cases hx : ∃ l, Tendsto f (𝓝[<] (φ x)) (𝓝 l)
  · rcases hx with ⟨l, hl⟩; rw [rightLim_eq_of_tendsto
      ((tendsto_comp_iff_of_map_eq φ h f l).mpr hl), leftLim_eq_of_tendsto hl]
  · rw [rightLim_eq_of_not_tendsto _ (by simpa [tendsto_comp_iff_of_map_eq φ h] using hx),
      leftLim_eq_of_not_tendsto _ hx]
private lemma pointJump_comp_affine (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    pointJump (fun t ↦ f (c * t + b)) x = pointJump f (c * x + b) := by
  let φ := affineHomeo c hc b; change pointJump (fun t ↦ f (φ t)) x = pointJump f (φ x)
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · obtain ⟨_, _, h1, h2⟩ := affineHomeo_maps_neg hc_neg b x
    rw [pointJump_def, pointJump_def, leftLim_comp_gt h1, rightLim_comp_lt h2]; ring
  · obtain ⟨_, _, h1, h2⟩ := affineHomeo_maps_pos hc_pos b x
    rw [pointJump_def, pointJump_def, leftLim_comp_lt h1, rightLim_comp_gt h2]
/-- Non-degenerate affine change of variables preserves 1D Schanuel integrability. -/
theorem IsIntegrable1D.comp_affine {f : ℝ → ℝ} (hf : IsIntegrable1D f) {c : ℝ} (hc : c ≠ 0)
    (b : ℝ) : IsIntegrable1D (fun t ↦ f (c * t + b)) := by
  let φ := affineHomeo c hc b
  refine ⟨(hf.1.preimage φ.injective.injOn).subset fun x hx hcont ↦
    hx (hcont.comp (by fun_prop : ContinuousAt (fun t ↦ c * t + b) x)), ?_⟩
  rcases lt_or_gt_of_ne hc with h | h
  · refine ⟨fun x ↦ ?_, ⟨_, (tendsto_comp_iff_of_map_eq φ (affineHomeo_maps_neg h b 0).1 f _).mpr
      hf.tendsto_atBot⟩, ⟨_, (tendsto_comp_iff_of_map_eq φ (affineHomeo_maps_neg h b 0).2.1 f
        _).mpr hf.tendsto_atTop⟩⟩
    obtain ⟨_, _, h1, h2⟩ := affineHomeo_maps_neg h b x
    exact ⟨⟨_, (tendsto_comp_iff_of_map_eq φ h1 f _).mpr (hf.tendsto_rightLim (φ x))⟩,
      ⟨_, (tendsto_comp_iff_of_map_eq φ h2 f _).mpr (hf.tendsto_leftLim (φ x))⟩⟩
  · refine ⟨fun x ↦ ?_, ⟨_, (tendsto_comp_iff_of_map_eq φ (affineHomeo_maps_pos h b 0).1 f _).mpr
      hf.tendsto_atTop⟩, ⟨_, (tendsto_comp_iff_of_map_eq φ (affineHomeo_maps_pos h b 0).2.1 f
        _).mpr hf.tendsto_atBot⟩⟩
    obtain ⟨_, _, h1, h2⟩ := affineHomeo_maps_pos h b x
    exact ⟨⟨_, (tendsto_comp_iff_of_map_eq φ h1 f _).mpr (hf.tendsto_leftLim (φ x))⟩,
      ⟨_, (tendsto_comp_iff_of_map_eq φ h2 f _).mpr (hf.tendsto_rightLim (φ x))⟩⟩
/-- Unconditional affine change-of-variables invariance for the 1D Schanuel integral. -/
theorem integral1D_comp_affine (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    integral1D (fun t ↦ f (c * t + b)) = integral1D f := by
  let φ := affineHomeo c hc b
  have hsum : (∑ᶠ x : ℝ, pointJump (fun t ↦ f (c * t + b)) x) = ∑ᶠ y : ℝ, pointJump f y := by
    rw [show pointJump (fun t ↦ f (c * t + b)) = fun x ↦ pointJump f (φ x) from
      funext (pointJump_comp_affine f hc b)]; exact finsum_comp_equiv φ.toEquiv
  have hφ : (fun t ↦ f (c * t + b)) = fun t ↦ f (φ t) := rfl
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · obtain ⟨hT, hB, _, _⟩ := affineHomeo_maps_neg hc_neg b 0
    rw [integral1D_def, integral1D_def, hsum, hφ,
      limUnder_comp_of_map_eq φ hT f, limUnder_comp_of_map_eq φ hB f]; ring
  · obtain ⟨hT, hB, _, _⟩ := affineHomeo_maps_pos hc_pos b 0
    rw [integral1D_def, integral1D_def, hsum, hφ,
      limUnder_comp_of_map_eq φ hT f, limUnder_comp_of_map_eq φ hB f]
/-- Translation preserves 1D Schanuel integrability. -/
theorem IsIntegrable1D.comp_add_right {f : ℝ → ℝ} (hf : IsIntegrable1D f) (b : ℝ) :
    IsIntegrable1D (fun t ↦ f (t + b)) := by simpa using hf.comp_affine one_ne_zero b
/-- Unconditional translation invariance of the 1D Schanuel integral. -/
theorem integral1D_comp_add_right (f : ℝ → ℝ) (b : ℝ) :
    integral1D (fun t ↦ f (t + b)) = integral1D f := by
  simpa using integral1D_comp_affine f one_ne_zero b
/-- Reflection preserves 1D Schanuel integrability. -/
theorem IsIntegrable1D.comp_neg {f : ℝ → ℝ} (hf : IsIntegrable1D f) :
    IsIntegrable1D (fun t ↦ f (-t)) := by simpa using hf.comp_affine (neg_ne_zero.mpr one_ne_zero) 0
/-- Unconditional reflection invariance of the 1D Schanuel integral. -/
theorem integral1D_comp_neg (f : ℝ → ℝ) : integral1D (fun t ↦ f (-t)) = integral1D f := by
  simpa using integral1D_comp_affine f (neg_ne_zero.mpr one_ne_zero) 0

/-! #### 1D Examples: Singletons, Intervals, Rays, and Counterexamples -/
private lemma tendsto_ind_of_ev {F : Filter ℝ} {s : Set ℝ} {c : ℝ}
    (h : ∀ᶠ y in F, s.indicator (fun _ ↦ (1 : ℝ)) y = c) :
    Tendsto (s.indicator (fun _ ↦ (1 : ℝ))) F (𝓝 c) :=
  tendsto_const_nhds.congr' (h.mono fun _ hy ↦ hy.symm)
private lemma indicator_ray_zero_spec {s : Set ℝ} (hs1 : Set.Iio 0 ⊆ s) (hs2 : s ⊆ Set.Iic 0) :
    IsIntegrable1D (s.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (s.indicator (fun _ ↦ (1 : ℝ))) = s.indicator (fun _ ↦ (1 : ℝ)) 0 - 1 := by
  let f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have h1 : ∀ {F : Filter ℝ} {u : Set ℝ}, u ∈ F → u ⊆ s → Tendsto f F (𝓝 1) := fun hu hus ↦
    tendsto_ind_of_ev (eventually_of_mem hu fun _ hy ↦ Set.indicator_of_mem (hus hy) _)
  have h0 : ∀ {F : Filter ℝ} {u : Set ℝ}, u ∈ F → Disjoint u s → Tendsto f F (𝓝 0) :=
    fun hu hdis ↦ tendsto_ind_of_ev (eventually_of_mem hu fun _ hy ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp hdis hy) _)
  have hdis0 : ∀ {u : Set ℝ}, (∀ y ∈ u, 0 < y) → Disjoint u s := fun hpos ↦
    Set.disjoint_left.mpr fun _ hy h ↦ not_le.mpr (hpos _ hy) (hs2 h)
  have hcont : ∀ x ∉ ({0} : Finset ℝ), ContinuousAt f x := fun x hx ↦ by
    rcases lt_or_gt_of_ne (Finset.notMem_singleton.mp hx) with hlt | hgt
    · exact (continuousAt_const (y := 1)).congr (eventually_of_mem (isOpen_Iio.mem_nhds hlt)
        fun _ hy ↦ (Set.indicator_of_mem (hs1 hy) (fun _ ↦ (1 : ℝ))).symm)
    · exact (continuousAt_const (y := 0)).congr (eventually_of_mem (isOpen_Ioi.mem_nhds hgt)
        fun _ hy ↦ (Set.indicator_of_notMem (fun h ↦ not_le.mpr hy (hs2 h)) _).symm)
  have hf : IsIntegrable1D f := isIntegrable1D_of_finite_discont hcont (fun x ↦ ⟨
    if hx : x ≤ 0 then ⟨1, h1 self_mem_nhdsWithin fun _ hy ↦ hs1 (lt_of_lt_of_le hy hx)⟩
    else ⟨0, h0 (Ioo_mem_nhdsLT (not_le.mp hx)) (hdis0 fun _ hy ↦ hy.1)⟩,
    if hx : x < 0 then ⟨1, h1 (Ioo_mem_nhdsGT hx) fun _ hy ↦ hs1 hy.2⟩
    else ⟨0, h0 self_mem_nhdsWithin (Set.disjoint_left.mpr fun _ hy h ↦
      not_lt.mpr ((hs2 h).trans (not_lt.mp hx)) hy)⟩⟩)
    ⟨0, h0 (Ioi_mem_atTop 0) (hdis0 fun _ hy ↦ hy)⟩ ⟨1, h1 (Iio_mem_atBot 0) hs1⟩
  refine ⟨hf, ?_⟩; rw [integral1D_eq_sum_finset (S := {0}) fun x hx ↦ by_contra fun h ↦
    hx (hcont x (by simpa using h)), Finset.sum_singleton, pointJump_def,
    leftLim_eq_of_tendsto (h1 (F := 𝓝[<] 0) self_mem_nhdsWithin hs1),
    rightLim_eq_of_tendsto (h0 (F := 𝓝[>] 0) self_mem_nhdsWithin (hdis0 fun _ hy ↦ hy)),
    (h0 (F := atTop) (Ioi_mem_atTop 0) (hdis0 fun _ hy ↦ hy)).limUnder_eq,
    (h1 (F := atBot) (Iio_mem_atBot 0) hs1).limUnder_eq]; ring
/-- The indicator of `Set.univ` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_univ :
    IsIntegrable1D ((Set.univ : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) := by
  simpa using IsIntegrable1D.const 1
/-- The 1D Schanuel integral of the indicator of `ℝ` is `-1`. -/
theorem integral1D_indicator_univ :
    integral1D ((Set.univ : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) = -1 := by simp
/-- The indicator of `∅` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_empty :
    IsIntegrable1D ((∅ : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) := by
  simpa using IsIntegrable1D.const 0
/-- The 1D Schanuel integral of the indicator of `∅` is `0`. -/
theorem integral1D_indicator_empty :
    integral1D ((∅ : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) = 0 := by simp
private lemma indicator_ray_spec {c b : ℝ} (hc : c ≠ 0) (s A : Set ℝ)
    (hs1 : Set.Iio 0 ⊆ s) (hs2 : s ⊆ Set.Iic 0)
    (hA : A.indicator (fun _ ↦ (1 : ℝ)) = fun t ↦ s.indicator (fun _ ↦ (1 : ℝ)) (c * t + b)) :
    IsIntegrable1D (A.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (A.indicator (fun _ ↦ (1 : ℝ))) = s.indicator (fun _ ↦ (1 : ℝ)) 0 - 1 := by
  have hr := indicator_ray_zero_spec hs1 hs2
  rw [hA, integral1D_comp_affine _ hc b]; exact ⟨hr.1.comp_affine hc b, hr.2⟩
private lemma Iio_spec (a : ℝ) : IsIntegrable1D ((Set.Iio a).indicator (fun _ ↦ (1 : ℝ))) ∧
    integral1D ((Set.Iio a).indicator (fun _ ↦ (1 : ℝ))) = -1 := by
  simpa using indicator_ray_spec one_ne_zero (Set.Iio 0) (Set.Iio a) Subset.rfl
    Set.Iio_subset_Iic_self (b := -a) (by ext t; by_cases h : t < a <;> simp [h, one_mul])
private lemma Ioi_spec (a : ℝ) : IsIntegrable1D ((Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))) ∧
    integral1D ((Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))) = -1 := by
  simpa using indicator_ray_spec (neg_ne_zero.mpr one_ne_zero) (Set.Iio 0) (Set.Ioi a) Subset.rfl
    Set.Iio_subset_Iic_self (b := a) (by ext t; by_cases h : a < t <;> simp [h])
private lemma Iic_spec (a : ℝ) : IsIntegrable1D ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ))) ∧
    integral1D ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  simpa using indicator_ray_spec one_ne_zero (Set.Iic 0) (Set.Iic a) Set.Iio_subset_Iic_self
    Subset.rfl (b := -a) (by ext t; by_cases h : t ≤ a <;> simp [h, one_mul])
private lemma Ici_spec (a : ℝ) : IsIntegrable1D ((Set.Ici a).indicator (fun _ ↦ (1 : ℝ))) ∧
    integral1D ((Set.Ici a).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  simpa using indicator_ray_spec (neg_ne_zero.mpr one_ne_zero) (Set.Iic 0) (Set.Ici a)
    Set.Iio_subset_Iic_self Subset.rfl (b := a) (by ext t; by_cases h : a ≤ t <;> simp [h])
/-- The indicator of `Set.Iio a` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Iio (a : ℝ) :
    IsIntegrable1D ((Set.Iio a).indicator (fun _ ↦ (1 : ℝ))) := (Iio_spec a).1
/-- The 1D Schanuel integral of `1_{(-∞, a)}` is `-1`. -/
theorem integral1D_indicator_Iio (a : ℝ) :
    integral1D ((Set.Iio a).indicator (fun _ ↦ (1 : ℝ))) = -1 := (Iio_spec a).2
/-- The indicator of `Set.Ioi a` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Ioi (a : ℝ) :
    IsIntegrable1D ((Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))) := (Ioi_spec a).1
/-- The 1D Schanuel integral of `1_{(a, +∞)}` is `-1`. -/
theorem integral1D_indicator_Ioi (a : ℝ) :
    integral1D ((Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))) = -1 := (Ioi_spec a).2
/-- The indicator of `Set.Iic a` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Iic (a : ℝ) :
    IsIntegrable1D ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ))) := (Iic_spec a).1
/-- The 1D Schanuel integral of `1_{(-∞, a]}` is `0`. -/
theorem integral1D_indicator_Iic (a : ℝ) :
    integral1D ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ))) = 0 := (Iic_spec a).2
/-- The indicator of `Set.Ici a` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Ici (a : ℝ) :
    IsIntegrable1D ((Set.Ici a).indicator (fun _ ↦ (1 : ℝ))) := (Ici_spec a).1
/-- The 1D Schanuel integral of `1_{[a, +∞)}` is `0`. -/
theorem integral1D_indicator_Ici (a : ℝ) :
    integral1D ((Set.Ici a).indicator (fun _ ↦ (1 : ℝ))) = 0 := (Ici_spec a).2
private lemma indicator_inter_spec {A B : Set ℝ} (hAB : ∀ t : ℝ, t ∈ A ∨ t ∈ B)
    (hA : IsIntegrable1D (A.indicator (fun _ ↦ (1 : ℝ))))
    (hB : IsIntegrable1D (B.indicator (fun _ ↦ (1 : ℝ)))) :
    IsIntegrable1D ((A ∩ B).indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D ((A ∩ B).indicator (fun _ ↦ (1 : ℝ))) =
        integral1D (A.indicator (fun _ ↦ (1 : ℝ))) +
          integral1D (B.indicator (fun _ ↦ (1 : ℝ))) + 1 := by
  have heq : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
      fun t ↦ (A.indicator (fun _ ↦ (1 : ℝ)) t + B.indicator (fun _ ↦ (1 : ℝ)) t) - 1 := by
    ext t; rcases hAB t with h1 | h2
    · by_cases h2 : t ∈ B <;> simp [h1, h2]
    · by_cases h1 : t ∈ A <;> simp [h1, h2]
  rw [heq]; refine ⟨(hA.add hB).sub (IsIntegrable1D.const 1), ?_⟩
  rw [integral1D_sub (hA.add hB) (IsIntegrable1D.const 1), integral1D_add hA hB, integral1D_const]
  ring
private lemma indicator_inter_ray {A B C : Set ℝ} {va vb : ℝ} (hC : A ∩ B = C)
    (hAB : ∀ t, t ∈ A ∨ t ∈ B)
    (hA : IsIntegrable1D (A.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (A.indicator (fun _ ↦ (1 : ℝ))) = va)
    (hB : IsIntegrable1D (B.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (B.indicator (fun _ ↦ (1 : ℝ))) = vb) :
    IsIntegrable1D (C.indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D (C.indicator (fun _ ↦ (1 : ℝ))) = va + vb + 1 := by
  have h := indicator_inter_spec hAB hA.1 hB.1; rw [hC, hA.2, hB.2] at h; exact h
private lemma sing_spec (a : ℝ) : IsIntegrable1D (({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) ∧
    integral1D (({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) = 1 := by
  simpa using indicator_inter_ray (C := ({a} : Set ℝ))
    (by ext t; simp [le_antisymm_iff, and_comm]) (le_total a) (Ici_spec a) (Iic_spec a)
private lemma Ioo_spec {a b : ℝ} (hab : a < b) :
    IsIntegrable1D ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) = -1 := by
  simpa using indicator_inter_ray Set.Ioi_inter_Iio
    (fun t ↦ (lt_or_ge a t).imp_right fun h ↦ h.trans_lt hab) (Ioi_spec a) (Iio_spec b)
private lemma Icc_spec {a b : ℝ} (hab : a ≤ b) :
    IsIntegrable1D ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) = 1 := by
  simpa using indicator_inter_ray Set.Ici_inter_Iic
    (fun t ↦ (le_or_gt a t).imp_right fun h ↦ h.le.trans hab) (Ici_spec a) (Iic_spec b)
private lemma Ico_spec {a b : ℝ} (hab : a ≤ b) :
    IsIntegrable1D ((Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D ((Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  simpa using indicator_inter_ray Set.Ici_inter_Iio
    (fun t ↦ (le_or_gt a t).imp_right fun h ↦ h.trans_le hab) (Ici_spec a) (Iio_spec b)
private lemma Ioc_spec {a b : ℝ} (hab : a ≤ b) :
    IsIntegrable1D ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))) ∧
      integral1D ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  simpa using indicator_inter_ray Set.Ioi_inter_Iic
    (fun t ↦ (lt_or_ge a t).imp_right fun h ↦ h.trans hab) (Ioi_spec a) (Iic_spec b)
/-- The indicator of a singleton `{a}` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_singleton (a : ℝ) :
    IsIntegrable1D (({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) := (sing_spec a).1
/-- The 1D Schanuel integral of `1_{{a}}` is `1`. -/
theorem integral1D_indicator_singleton (a : ℝ) :
    integral1D (({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) = 1 := (sing_spec a).2
/-- The indicator of `Set.Ioo a b` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Ioo (a b : ℝ) :
    IsIntegrable1D ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) :=
  if h : a < b then (Ioo_spec h).1
  else by rw [Set.Ioo_eq_empty h]; exact isIntegrable1D_indicator_empty
/-- The 1D Schanuel integral of `1_{(a, b)}` with `a < b` is `-1`. -/
theorem integral1D_indicator_Ioo {a b : ℝ} (hab : a < b) :
    integral1D ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) = -1 := (Ioo_spec hab).2
/-- When `b ≤ a`, `Set.Ioo a b` is empty and has 1D Schanuel integral `0`. -/
theorem integral1D_indicator_Ioo_of_le {a b : ℝ} (hba : b ≤ a) :
    integral1D ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  rw [Set.Ioo_eq_empty (not_lt.mpr hba), integral1D_indicator_empty]
/-- The indicator of `Set.Icc a b` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Icc (a b : ℝ) :
    IsIntegrable1D ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) :=
  if h : a ≤ b then (Icc_spec h).1
  else by rw [Set.Icc_eq_empty h]; exact isIntegrable1D_indicator_empty
/-- The 1D Schanuel integral of `1_{[a, b]}` with `a ≤ b` is `1`. -/
theorem integral1D_indicator_Icc {a b : ℝ} (hab : a ≤ b) :
    integral1D ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) = 1 := (Icc_spec hab).2
/-- When `b < a`, `Set.Icc a b` is empty and has 1D Schanuel integral `0`. -/
theorem integral1D_indicator_Icc_of_lt {a b : ℝ} (hba : b < a) :
    integral1D ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  rw [Set.Icc_eq_empty (not_le.mpr hba), integral1D_indicator_empty]
/-- The indicator of `Set.Ico a b` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Ico (a b : ℝ) :
    IsIntegrable1D ((Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))) :=
  if h : a ≤ b then (Ico_spec h).1
  else by rw [Set.Ico_eq_empty (by linarith)]; exact isIntegrable1D_indicator_empty
/-- The 1D Schanuel integral of `1_{[a, b)}` is `0`. -/
theorem integral1D_indicator_Ico (a b : ℝ) :
    integral1D ((Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))) = 0 :=
  if h : a ≤ b then (Ico_spec h).2
  else by rw [Set.Ico_eq_empty (by linarith), integral1D_indicator_empty]
/-- The indicator of `Set.Ioc a b` is 1D Schanuel integrable. -/
theorem isIntegrable1D_indicator_Ioc (a b : ℝ) :
    IsIntegrable1D ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))) :=
  if h : a ≤ b then (Ioc_spec h).1
  else by rw [Set.Ioc_eq_empty (by linarith)]; exact isIntegrable1D_indicator_empty
/-- The 1D Schanuel integral of `1_{(a, b]}` is `0`. -/
theorem integral1D_indicator_Ioc (a b : ℝ) :
    integral1D ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))) = 0 :=
  if h : a ≤ b then (Ioc_spec h).2
  else by rw [Set.Ioc_eq_empty (by linarith), integral1D_indicator_empty]
/-- Negative witness: `1_ℤ` has infinitely many discontinuities and is not 1D integrable. -/
theorem not_isIntegrable1D_indicator_int_range :
    ¬ IsIntegrable1D ((Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) := by
  intro ⟨hfin, _⟩; refine Set.infinite_range_of_injective Int.cast_injective (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩ hcont
  have hmem : {x : ℝ | |(Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℝ)) x - 1| < 1 / 2} ∈
      𝓝 (n : ℝ) := by
    have hb : Metric.ball (1 : ℝ) (1 / 2) ∈
        𝓝 ((Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℝ)) (n : ℝ)) := by
      rw [Set.indicator_of_mem (Set.mem_range_self n)]; exact Metric.ball_mem_nhds 1 (by norm_num)
    simpa [Metric.ball, Real.dist_eq] using hcont.tendsto hb
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hmem; let ε := min (δ / 2) (1 / 2 : ℝ)
  have hεpos : 0 < ε := lt_min (half_pos hδpos) (by norm_num)
  have hnot : (n : ℝ) - ε ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨m, hm⟩
    have h1 : n - 1 < m := by
      exact_mod_cast (by have : ε ≤ 1 / 2 := min_le_right _ _; linarith : (n : ℝ) - 1 < (m : ℝ))
    have h2 : m < n := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ))
    omega
  have hval := hδ (by
    rw [Metric.mem_ball, Real.dist_eq, show (n : ℝ) - ε - (n : ℝ) = -ε by ring, abs_neg,
      abs_of_pos hεpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos))
  rw [Set.mem_ofPred_eq, Set.indicator_of_notMem hnot] at hval; norm_num at hval
/-- Negative witness: `Real.sin` has no limit at `+∞` and is not 1D Schanuel integrable. -/
theorem not_isIntegrable1D_sin : ¬ IsIntegrable1D Real.sin := by
  intro ⟨_, _, ⟨lPos, hlPos⟩, _⟩
  have h1 := (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const Real.pi_pos
  have h2 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1 / 2) * Real.pi) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have hs0 : Tendsto (fun n : ℕ ↦ Real.sin (2 * (n : ℝ) * Real.pi)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n : ℕ ↦ by dsimp only; rw [show
      2 * (n : ℝ) * Real.pi = 0 + (n : ℝ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_zero])
  have hs1 : Tendsto (fun n : ℕ ↦ Real.sin ((2 * (n : ℝ) + 1 / 2) * Real.pi)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n : ℕ ↦ by dsimp only; rw [show
      (2 * (n : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two])
  linarith [tendsto_nhds_unique (hlPos.comp h1) hs0, tendsto_nhds_unique (hlPos.comp h2) hs1]

end OneDimensional

end Papers.arxiv_2607_07180
