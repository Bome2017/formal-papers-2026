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

public import Papers.arxiv_2610_39317.SignedKernels

/-!
# Induced Pattern Conditioning and Four-Vertex Bounds

Induced subgraph conditioning and density bounds for graphs containing an induced `P_4`,
`2K_2`, or `C_4` (`lem:patterns`), from Section 2.2 of Jun Yue's paper
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».HasInducedTwoK2`, `Papers.«arxiv-2610.39317».HasInducedP4`,
  `Papers.«arxiv-2610.39317».HasInducedC4`, `Papers.«arxiv-2610.39317».HasInducedPaw`,
  `Papers.«arxiv-2610.39317».HasInducedDiamond`: Induced 4-vertex pattern predicates.
* `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_induced`,
  `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_hasInducedTwoK2`,
  `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_hasInducedP4`,
  `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_hasInducedC4`,
  `Papers.«arxiv-2610.39317».lemma_patterns`: Induced subgraph conditioning and density bounds.

## Source correspondence

Lemma `lem:patterns` in Section 2.2 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section InducedPatterns

/-- `F` contains an induced copy of `2K_2` (two disjoint edges with no edges between them). -/
def HasInducedTwoK2 {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F.Adj a b ∧ F.Adj c d ∧ ¬ F.Adj a c ∧ ¬ F.Adj a d ∧ ¬ F.Adj b c ∧ ¬ F.Adj b d

@[simp]
theorem hasInducedTwoK2_iff {V : Type*} (F : SimpleGraph V) :
    HasInducedTwoK2 F ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj c d ∧ ¬ F.Adj a c ∧ ¬ F.Adj a d ∧ ¬ F.Adj b c ∧ ¬ F.Adj b d :=
  Iff.rfl

/-- `F` contains an induced four-vertex path `P_4`. -/
def HasInducedP4 {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ ¬ F.Adj a c ∧ ¬ F.Adj a d ∧ ¬ F.Adj b d

@[simp]
theorem hasInducedP4_iff {V : Type*} (F : SimpleGraph V) :
    HasInducedP4 F ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ ¬ F.Adj a c ∧ ¬ F.Adj a d ∧ ¬ F.Adj b d :=
  Iff.rfl

/-- `F` contains an induced four-cycle `C_4`. -/
def HasInducedC4 {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a ∧ ¬ F.Adj a c ∧ ¬ F.Adj b d

@[simp]
theorem hasInducedC4_iff {V : Type*} (F : SimpleGraph V) :
    HasInducedC4 F ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a ∧ ¬ F.Adj a c ∧ ¬ F.Adj b d :=
  Iff.rfl

/-- `F` contains an induced paw (a triangle with one pendant edge). -/
def HasInducedPaw {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F.Adj a b ∧ F.Adj b c ∧ F.Adj a c ∧ F.Adj a d ∧ ¬ F.Adj b d ∧ ¬ F.Adj c d

@[simp]
theorem hasInducedPaw_iff {V : Type*} (F : SimpleGraph V) :
    HasInducedPaw F ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj a c ∧ F.Adj a d ∧ ¬ F.Adj b d ∧ ¬ F.Adj c d :=
  Iff.rfl

/-- `F` contains an induced diamond (`K_4` minus an edge). -/
def HasInducedDiamond {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F.Adj a b ∧ F.Adj a c ∧ F.Adj b c ∧ F.Adj a d ∧ F.Adj b d ∧ ¬ F.Adj c d

@[simp]
theorem hasInducedDiamond_iff {V : Type*} (F : SimpleGraph V) :
    HasInducedDiamond F ↔ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj a c ∧ F.Adj b c ∧ F.Adj a d ∧ F.Adj b d ∧ ¬ F.Adj c d :=
  Iff.rfl

end InducedPatterns

section ConditioningHelpers

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 :=
  (abs_mul a b).trans_le ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ 1) : |∏ i ∈ s, g i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact abs_mul_le_one (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sum_mul_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, f a) * (∑ b : β, g b) = ∑ a : α, ∑ b : β, f a * g b := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum ..

private def finFourEquiv {α : Type*} : (Fin 4 → α) ≃ α × α × α × α where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

end ConditioningHelpers

section FiniteProbability

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma integral_eq_sum (f : Ω → ℝ) :
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma kernelTestIntegral_eq_sum (K : Ω → Ω → ℝ) (u v : Ω → ℝ) :
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    kernelTestIntegral μ K u v =
      ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * u x * v y * K x y := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelTestIntegral_def, integral_prod _ Integrable.of_finite]
  simp only [integral_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma kernelOp_eq_sum (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    kernelOp μ K f x = ∑ y : Ω, μ.real {y} * K x y * f y := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelOp_def, integral_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma weightedHomDensity_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (K : Ω → Ω → ℝ) (f : U → Ω → ℝ) :
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    weightedHomDensity μ F K f =
      ∑ x : U → Ω, (∏ u : U, μ.real {x u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor K x e) * (∏ u : U, f u (x u)) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [weightedHomDensity_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : (Measure.pi fun _ : U ↦ μ).real {x} = ∏ u : U, μ.real {x u} := by
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  rw [smul_eq_mul, hpi, mul_assoc]

/-- Induced subgraph conditioning: if `P` embeds as an induced subgraph of `F`, any uniform bound
`B` on `|weightedHomDensity μ P U g|` over `[-1, 1]`-valued weights `g` also bounds
`|weightedHomDensity μ F U f|` for all `[-1, 1]`-valued weights `f`. -/
theorem abs_weightedHomDensity_le_of_induced {V₀ V : Type*} [Fintype V₀] [Fintype V]
    {P : SimpleGraph V₀} [DecidableRel P.Adj] {F : SimpleGraph V} [DecidableRel F.Adj]
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (ι : V₀ ↪ V) (hι : ∀ a b, F.Adj (ι a) (ι b) ↔ P.Adj a b)
    {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1)
    {B : ℝ} (hB : ∀ g : V₀ → Ω → ℝ, (∀ a x, |g a x| ≤ 1) → |weightedHomDensity μ P U g| ≤ B) :
    |weightedHomDensity μ F U f| ≤ B := by
  classical
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let R := {w : V // w ∉ Set.range ι}
  let eV : V₀ ⊕ R ≃ V :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun v ↦ if h : v ∈ Set.range ι then Sum.inl h.choose else Sum.inr ⟨v, h⟩
      left_inv := by
        rintro (a | w)
        · have ha : ι a ∈ Set.range ι := ⟨a, rfl⟩
          simp only [Sum.elim_inl, ha, ↓reduceDIte]
          exact congrArg Sum.inl (ι.injective ha.choose_spec)
        · simp only [Sum.elim_inr, w.2, ↓reduceDIte, Subtype.coe_eta]
      right_inv := fun v ↦ by
        dsimp only; split_ifs with hv
        · exact hv.choose_spec
        · rfl }
  let eFun : (V₀ → Ω) × (R → Ω) ≃ (V → Ω) :=
    { toFun := fun p v ↦ Sum.elim p.1 p.2 (eV.symm v)
      invFun := fun x ↦ (fun a ↦ x (ι a), fun w ↦ x w.1)
      left_inv := fun ⟨y, z⟩ ↦ by
        ext v
        · simp [show eV.symm (ι v) = Sum.inl v from eV.symm_apply_eq.mpr rfl]
        · simp [show eV.symm v.1 = Sum.inr v from eV.symm_apply_eq.mpr rfl]
      right_inv := fun x ↦ by
        ext v; dsimp only; have hv := eV.apply_symm_apply v
        rcases h : eV.symm v with a | w <;> rw [h] at hv <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · exact congrArg x hv
        · exact congrArg x hv }
  have heFun_ι : ∀ (y : V₀ → Ω) (z : R → Ω) (a : V₀), eFun (y, z) (ι a) = y a := fun y z a ↦ by
    simp [eFun, show eV.symm (ι a) = Sum.inl a from eV.symm_apply_eq.mpr rfl]
  have heFun_R : ∀ (y : V₀ → Ω) (z : R → Ω) (w : R), eFun (y, z) w.1 = z w := fun y z w ↦ by
    simp [eFun, show eV.symm w.1 = Sum.inr w from eV.symm_apply_eq.mpr rfl]
  let pQ : Sym2 V → Prop := fun e ↦ ∀ u ∈ e, u ∈ Set.range ι
  let pR : Sym2 V → Prop := fun e ↦ ∀ u ∈ e, u ∉ Set.range ι
  let edgeFactorR : (R → Ω) → Sym2 V → ℝ := fun z e ↦
    Sym2.lift ⟨fun u v ↦
      if hu : u ∈ Set.range ι then 0 else if hv : v ∈ Set.range ι then 0 else
        U (z ⟨u, hu⟩) (z ⟨v, hv⟩),
      fun u v ↦ by
        by_cases hu : u ∈ Set.range ι <;> by_cases hv : v ∈ Set.range ι <;> simp [hu, hv, hUsymm]⟩ e
  let c : (R → Ω) → ℝ := fun z ↦
    (∏ w : R, f w.1 (z w)) * ∏ e ∈ (F.edgeFinset.filter (fun e ↦ ¬ pQ e)).filter pR,
      edgeFactorR z e
  let g : (R → Ω) → V₀ → Ω → ℝ := fun z a x ↦
    f (ι a) x * ∏ w ∈ Finset.univ.filter (fun w : R ↦ F.Adj (ι a) w.1), U x (z w)
  have hc_abs : ∀ z, |c z| ≤ 1 := fun z ↦ abs_mul_le_one
    (abs_prod_le_one Finset.univ _ fun w _ ↦ hf w.1 (z w))
    (abs_prod_le_one _ _ fun e _ ↦ by
      rcases e with ⟨u, v⟩; dsimp only [edgeFactorR]; simp only [Sym2.lift_mk]
      split_ifs <;> simp [hUbdd])
  have hg_abs : ∀ z a x, |g z a x| ≤ 1 := fun z a x ↦
    abs_mul_le_one (hf (ι a) x) (abs_prod_le_one _ _ fun w _ ↦ hUbdd x (z w))
  have hsplit_term : ∀ (y : V₀ → Ω) (z : R → Ω),
      (∏ u : V, μ.real {eFun (y, z) u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor U (eFun (y, z)) e) *
        (∏ u : V, f u (eFun (y, z) u)) =
      (∏ w : R, μ.real {z w}) * c z *
        ((∏ a : V₀, μ.real {y a}) * (∏ e ∈ P.edgeFinset, kernelEdgeFactor U y e) *
          (∏ a : V₀, g z a (y a))) := fun y z ↦ by
    have hprod_μ : (∏ u : V, μ.real {eFun (y, z) u}) =
        (∏ a : V₀, μ.real {y a}) * (∏ w : R, μ.real {z w}) := by
      rw [← Fintype.prod_equiv eV (fun s ↦ μ.real {eFun (y, z) (eV s)})
        (fun u ↦ μ.real {eFun (y, z) u}) (fun _ ↦ rfl), Fintype.prod_sum_type]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a _ ↦ by simp [eV, heFun_ι])
        (Finset.prod_congr rfl fun w _ ↦ by simp [eV, heFun_R])
    have hprod_f : (∏ u : V, f u (eFun (y, z) u)) =
        (∏ a : V₀, f (ι a) (y a)) * (∏ w : R, f w.1 (z w)) := by
      rw [← Fintype.prod_equiv eV (fun s ↦ f (eV s) (eFun (y, z) (eV s)))
        (fun u ↦ f u (eFun (y, z) u)) (fun _ ↦ rfl), Fintype.prod_sum_type]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a _ ↦ by simp [eV, heFun_ι])
        (Finset.prod_congr rfl fun w _ ↦ by simp [eV, heFun_R])
    have hpart1 := Finset.prod_filter_mul_prod_filter_not F.edgeFinset pQ
      (fun e ↦ kernelEdgeFactor U (eFun (y, z)) e)
    have hpart2 := Finset.prod_filter_mul_prod_filter_not (F.edgeFinset.filter (fun e ↦ ¬ pQ e)) pR
      (fun e ↦ kernelEdgeFactor U (eFun (y, z)) e)
    have hQ : (∏ e ∈ F.edgeFinset.filter pQ, kernelEdgeFactor U (eFun (y, z)) e) =
        ∏ e ∈ P.edgeFinset, kernelEdgeFactor U y e := by
      symm; refine Finset.prod_bij (fun e _ ↦ Sym2.map ι e) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ he
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨(hι a b).2 he, fun u hu ↦ ?_⟩
        rcases Sym2.mem_iff.1 (by simpa using hu) with rfl | rfl <;> exact ⟨_, rfl⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        change s(ι a₁, ι b₁) = s(ι a₂, ι b₂) at h
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨ι.injective ha, ι.injective hb⟩
        · exact Or.inr ⟨ι.injective ha, ι.injective hb⟩
      · rintro ⟨u, v⟩ he'
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
        obtain ⟨a, rfl⟩ := he'.2 u (by simp); obtain ⟨b, rfl⟩ := he'.2 v (by simp)
        exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 ((hι a b).1 he'.1), rfl⟩
      · rintro ⟨a, b⟩ _
        change kernelEdgeFactor U y s(a, b) = kernelEdgeFactor U (eFun (y, z)) s(ι a, ι b)
        simp only [kernelEdgeFactor_mk_of_symm hUsymm, heFun_ι]
    have hR : (∏ e ∈ (F.edgeFinset.filter (fun e ↦ ¬ pQ e)).filter pR,
          kernelEdgeFactor U (eFun (y, z)) e) =
        ∏ e ∈ (F.edgeFinset.filter (fun e ↦ ¬ pQ e)).filter pR, edgeFactorR z e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hpR : pR e := (Finset.mem_filter.1 he).2
      rcases e with ⟨u, v⟩
      have hu : u ∉ Set.range ι := hpR u (by simp)
      have hv : v ∉ Set.range ι := hpR v (by simp)
      simp only [kernelEdgeFactor_mk_of_symm hUsymm, edgeFactorR, Sym2.lift_mk, hu, hv,
        ↓reduceDIte, heFun_R y z ⟨u, hu⟩, heFun_R y z ⟨v, hv⟩]
    have hCross : (∏ e ∈ (F.edgeFinset.filter (fun e ↦ ¬ pQ e)).filter (fun e ↦ ¬ pR e),
          kernelEdgeFactor U (eFun (y, z)) e) =
        ∏ a : V₀, ∏ w ∈ Finset.univ.filter (fun w : R ↦ F.Adj (ι a) w.1), U (y a) (z w) := by
      have hpair : (∏ a : V₀, ∏ w ∈ Finset.univ.filter (fun w : R ↦ F.Adj (ι a) w.1),
            U (y a) (z w)) =
          ∏ p ∈ Finset.univ.filter (fun p : V₀ × R ↦ F.Adj (ι p.1) p.2.1), U (y p.1) (z p.2) := by
        simp only [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
      rw [hpair]; symm
      refine Finset.prod_bij (fun (p : V₀ × R) _ ↦ s(ι p.1, p.2.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, w⟩ hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨⟨hp.2, fun hq ↦ w.2 (hq w.1 (by simp))⟩, fun hr ↦ hr (ι a) (by simp) ⟨a, rfl⟩⟩
      · intro ⟨a₁, w₁⟩ _ ⟨a₂, w₂⟩ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨ha, hw⟩ | ⟨h1, _⟩
        · exact Prod.ext (ι.injective ha) (Subtype.ext hw)
        · exact False.elim (w₂.2 ⟨a₁, h1⟩)
      · intro e' he'
        rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
        obtain ⟨⟨hadj, hnq⟩, hnr⟩ := he'
        have hex_in : ∃ u ∈ e', u ∈ Set.range ι := by by_contra hn; push Not at hn; exact hnr hn
        have hex_out : ∃ v ∈ e', v ∉ Set.range ι := by by_contra hn; push Not at hn; exact hnq hn
        obtain ⟨u, hu_mem, ⟨a, rfl⟩⟩ := hex_in
        obtain ⟨v, hv_mem, hv_out⟩ := hex_out
        rcases e' with ⟨p, q⟩
        have he_eq : s(p, q) = s(ι a, v) := by
          rcases Sym2.mem_iff.1 hu_mem with rfl | rfl <;>
            rcases Sym2.mem_iff.1 hv_mem with rfl | rfl
          · exact False.elim (hv_out ⟨a, rfl⟩)
          · rfl
          · rw [Sym2.eq_swap]
          · exact False.elim (hv_out ⟨a, rfl⟩)
        change s(p, q) ∈ F.edgeSet at hadj; rw [he_eq] at hadj
        refine ⟨(a, ⟨v, hv_out⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, ?_⟩
        change s(ι a, v) = s(p, q); exact he_eq.symm
      · intro ⟨a, w⟩ _; rw [kernelEdgeFactor_mk_of_symm hUsymm, heFun_ι, heFun_R]
    have hg_prod : (∏ a : V₀, g z a (y a)) =
        (∏ a : V₀, f (ι a) (y a)) *
          (∏ a : V₀, ∏ w ∈ Finset.univ.filter (fun w : R ↦ F.Adj (ι a) w.1), U (y a) (z w)) := by
      simp only [g, Finset.prod_mul_distrib]
    rw [hprod_μ, hprod_f, ← hpart1, ← hpart2, hQ, hR, hCross]
    dsimp only [c]; rw [hg_prod]; ring
  have hmain : weightedHomDensity μ F U f =
      ∑ z : R → Ω, (∏ w : R, μ.real {z w}) * c z * weightedHomDensity μ P U (g z) := by
    rw [weightedHomDensity_eq_sum]
    rw [← Fintype.sum_equiv eFun (fun p ↦ (∏ u : V, μ.real {eFun p u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor U (eFun p) e) * (∏ u : V, f u (eFun p u)))
      (fun x ↦ (∏ u : V, μ.real {x u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor U x e) * (∏ u : V, f u (x u))) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type, hsplit_term]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [weightedHomDensity_eq_sum, Finset.mul_sum]
  rw [hmain]
  have hpi_sum : ∑ z : R → Ω, ∏ w : R, μ.real {z w} = 1 := by
    have h1 : ∫ _ : R → Ω, (1 : ℝ) ∂(Measure.pi fun _ : R ↦ μ) =
        ∑ z : R → Ω, (Measure.pi fun _ : R ↦ μ).real {z} • (1 : ℝ) :=
      integral_fintype Integrable.of_finite
    have h2 : (∫ _ : R → Ω, (1 : ℝ) ∂Measure.pi fun _ : R ↦ μ) = 1 := by simp
    rw [h2] at h1
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans h1.symm
    have hpi : (Measure.pi fun _ : R ↦ μ).real {z} = ∏ w : R, μ.real {z w} := by
      rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl
    rw [smul_eq_mul, mul_one, hpi]
  calc
    |∑ z : R → Ω, (∏ w : R, μ.real {z w}) * c z * weightedHomDensity μ P U (g z)|
        ≤ ∑ z : R → Ω, |(∏ w : R, μ.real {z w}) * c z * weightedHomDensity μ P U (g z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : R → Ω, (∏ w : R, μ.real {z w}) * B := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hnn : 0 ≤ ∏ w : R, μ.real {z w} := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
      rw [abs_mul, abs_mul, abs_of_nonneg hnn, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (hc_abs z) (hB (g z) (hg_abs z)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul B)) hnn
    _ = (∑ z : R → Ω, ∏ w : R, μ.real {z w}) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hpi_sum, one_mul]

private def twoK2Graph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private instance instDecidableRelTwoK2Graph : DecidableRel twoK2Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private def p4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private instance instDecidableRelP4Graph : DecidableRel p4Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private def finFourEmbedding {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 4 ↪ V :=
  ⟨![a, b, c, d], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij hab | exact absurd hij.symm hab
      | exact absurd hij hac | exact absurd hij.symm hac
      | exact absurd hij had | exact absurd hij.symm had
      | exact absurd hij hbc | exact absurd hij.symm hbc
      | exact absurd hij hbd | exact absurd hij.symm hbd
      | exact absurd hij hcd | exact absurd hij.symm hcd⟩

@[simp]
private lemma finFourEmbedding_apply {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 4) :
    finFourEmbedding a b c d hab hac had hbc hbd hcd i = ![a, b, c, d] i :=
  rfl

private lemma abs_weightedHomDensity_twoK2_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (g : Fin 4 → Ω → ℝ) (hg : ∀ a x, |g a x| ≤ 1) :
    |weightedHomDensity μ twoK2Graph U g| ≤ 16 * (kernelCutNorm μ U) ^ 2 := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hedge : twoK2Graph.edgeFinset = {s(0, 1), s(2, 3)} := by decide
  have heq : weightedHomDensity μ twoK2Graph U g =
      kernelTestIntegral μ U (g 0) (g 1) * kernelTestIntegral μ U (g 2) (g 3) := by
    rw [weightedHomDensity_eq_sum]
    rw [Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
      (μ.real {p.1} * μ.real {p.2.1} * g 0 p.1 * g 1 p.2.1 * U p.1 p.2.1) *
        (μ.real {p.2.2.1} * μ.real {p.2.2.2} * g 2 p.2.2.1 * g 3 p.2.2.2 *
          U p.2.2.1 p.2.2.2))]
    · simp only [Fintype.sum_prod_type]
      rw [kernelTestIntegral_eq_sum, kernelTestIntegral_eq_sum, sum_mul_sum]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sum_mul_sum, Finset.sum_comm]
    · intro x
      rw [hedge, Finset.prod_insert (by decide), Finset.prod_singleton,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [finFourEquiv, Equiv.coe_fn_mk]; ring
  rw [heq, abs_mul]
  have hd : 0 ≤ kernelCutNorm μ U := kernelCutNorm_nonneg μ U
  exact (mul_le_mul (abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ U (hg 0) (hg 1))
    (abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ U (hg 2) (hg 3))
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_weightedHomDensity_p4_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) (g : Fin 4 → Ω → ℝ) (hg : ∀ a x, |g a x| ≤ 1) :
    |weightedHomDensity μ p4Graph U g| ≤ 16 * (kernelCutNorm μ U) ^ 2 := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hedge : p4Graph.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by decide
  have heq : weightedHomDensity μ p4Graph U g =
      ∫ x₁, ∫ x₂, g 1 x₁ * g 2 x₂ * U x₁ x₂ * kernelOp μ U (g 0) x₁ *
        kernelOp μ U (g 3) x₂ ∂μ ∂μ := by
    rw [weightedHomDensity_eq_sum]
    rw [Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
      μ.real {p.2.1} * μ.real {p.2.2.1} * g 1 p.2.1 * g 2 p.2.2.1 * U p.2.1 p.2.2.1 *
        (μ.real {p.1} * U p.2.1 p.1 * g 0 p.1) *
        (μ.real {p.2.2.2} * U p.2.2.1 p.2.2.2 * g 3 p.2.2.2))]
    · simp only [Fintype.sum_prod_type, integral_eq_sum, kernelOp_eq_sum, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ by ring
    · intro x
      rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, kernelEdgeFactor_mk_of_symm hUsymm,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [finFourEquiv, Equiv.coe_fn_mk]; rw [hUsymm (x 0) (x 1)]; ring
  rw [heq]
  have hle : |∫ x₁, ∫ x₂, g 1 x₁ * g 2 x₂ * U x₁ x₂ * kernelOp μ U (g 0) x₁ *
        kernelOp μ U (g 3) x₂ ∂μ ∂μ| ≤
      (∫ x₁, |kernelOp μ U (g 0) x₁| ∂μ) * ∫ x₂, |kernelOp μ U (g 3) x₂| ∂μ := by
    simp only [integral_eq_sum]; rw [sum_mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₂ _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    have h12u : |g 1 x₁| * |g 2 x₂| * |U x₁ x₂| ≤ 1 :=
      (mul_le_mul ((mul_le_mul (hg 1 x₁) (hg 2 x₂) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)) (hUbdd x₁ x₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    calc
      μ.real {x₁} * (μ.real {x₂} * (|g 1 x₁| * |g 2 x₂| * |U x₁ x₂| *
          |kernelOp μ U (g 0) x₁| * |kernelOp μ U (g 3) x₂|))
          ≤ μ.real {x₁} * (μ.real {x₂} * (1 *
              |kernelOp μ U (g 0) x₁| * |kernelOp μ U (g 3) x₂|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12u (abs_nonneg _))
            (abs_nonneg _)) measureReal_nonneg) measureReal_nonneg
      _ = μ.real {x₁} * |kernelOp μ U (g 0) x₁| * (μ.real {x₂} * |kernelOp μ U (g 3) x₂|) := by
          ring
  have hd : 0 ≤ kernelCutNorm μ U := kernelCutNorm_nonneg μ U
  have hbd : ∀ a : Fin 4, (∫ x, |kernelOp μ U (g a) x| ∂μ) ≤ 4 * kernelCutNorm μ U := fun a ↦
    (integral_abs_kernelOp_le μ U (g a)).trans
      ((mul_le_mul_of_nonneg_left (Real.iSup_le (fun x ↦ hg a x) zero_le_one)
        (by positivity)).trans_eq (mul_one _))
  exact hle.trans ((mul_le_mul (hbd 0) (hbd 3) (integral_nonneg fun _ ↦ abs_nonneg _)
    (by positivity)).trans_eq (by ring))

private lemma abs_weightedHomDensity_c4_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) (g : Fin 4 → Ω → ℝ) (hg : ∀ a x, |g a x| ≤ 1) :
    |weightedHomDensity μ (SimpleGraph.cycleGraph 4) U g| ≤
      8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hedge : (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(0, 3), s(1, 2), s(2, 3)} := by
    decide
  have heq : weightedHomDensity μ (SimpleGraph.cycleGraph 4) U g =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
        g 0 x₀ * U x₀ x₁ * g 1 x₁ * U x₁ x₂ * g 2 x₂ * U x₂ x₃ * g 3 x₃ * U x₃ x₀
        ∂μ ∂μ ∂μ ∂μ := by
    rw [weightedHomDensity_eq_sum]
    rw [Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
      μ.real {p.1} * μ.real {p.2.1} * μ.real {p.2.2.1} * μ.real {p.2.2.2} *
        (g 0 p.1 * U p.1 p.2.1 * g 1 p.2.1 * U p.2.1 p.2.2.1 * g 2 p.2.2.1 *
          U p.2.2.1 p.2.2.2 * g 3 p.2.2.2 * U p.2.2.2 p.1))]
    · simp only [Fintype.sum_prod_type, integral_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
        Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ by ring
    · intro x
      rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [finFourEquiv, Equiv.coe_fn_mk]; rw [hUsymm (x 0) (x 3)]; ring
  rw [heq]
  exact (abs_trace_four_weighted_le μ hUsymm (hg 0) (hg 1) (hg 2) (hg 3)).trans
    (lemma_fourthtrace μ U hUsymm hUbdd).2

private lemma finFourEmbedding_adj_iff {V : Type*} {F : SimpleGraph V} {H : SimpleGraph (Fin 4)}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d)
    (eab : F.Adj a b ↔ H.Adj 0 1) (eac : F.Adj a c ↔ H.Adj 0 2) (ead : F.Adj a d ↔ H.Adj 0 3)
    (ebc : F.Adj b c ↔ H.Adj 1 2) (ebd : F.Adj b d ↔ H.Adj 1 3) (ecd : F.Adj c d ↔ H.Adj 2 3)
    (i j : Fin 4) :
    F.Adj (finFourEmbedding a b c d hab hac had hbc hbd hcd i)
      (finFourEmbedding a b c d hab hac had hbc hbd hcd j) ↔ H.Adj i j := by
  simp only [finFourEmbedding_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  · exact iff_of_false (F.loopless.irrefl _) (H.loopless.irrefl _)
  · exact eab
  · exact eac
  · exact ead
  · exact (F.adj_comm b a).trans (eab.trans (H.adj_comm 0 1))
  · exact iff_of_false (F.loopless.irrefl _) (H.loopless.irrefl _)
  · exact ebc
  · exact ebd
  · exact (F.adj_comm c a).trans (eac.trans (H.adj_comm 0 2))
  · exact (F.adj_comm c b).trans (ebc.trans (H.adj_comm 1 2))
  · exact iff_of_false (F.loopless.irrefl _) (H.loopless.irrefl _)
  · exact ecd
  · exact (F.adj_comm d a).trans (ead.trans (H.adj_comm 0 3))
  · exact (F.adj_comm d b).trans (ebd.trans (H.adj_comm 1 3))
  · exact (F.adj_comm d c).trans (ecd.trans (H.adj_comm 2 3))
  · exact iff_of_false (F.loopless.irrefl _) (H.loopless.irrefl _)

/-- Weighted homomorphism density bound for graphs containing an induced `2K_2`. -/
theorem abs_weightedHomDensity_le_of_hasInducedTwoK2 {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (hF : HasInducedTwoK2 F) {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    |weightedHomDensity μ F U f| ≤ 16 * (kernelCutNorm μ U) ^ 2 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nad, nbc, nbd⟩ := hF
  exact abs_weightedHomDensity_le_of_induced μ hUsymm hUbdd
    (finFourEmbedding a b c d hab hac had hbc hbd hcd)
    (finFourEmbedding_adj_iff hab hac had hbc hbd hcd
      (iff_of_true eab (by decide)) (iff_of_false nac (by decide)) (iff_of_false nad (by decide))
      (iff_of_false nbc (by decide)) (iff_of_false nbd (by decide)) (iff_of_true ecd (by decide)))
    hf (abs_weightedHomDensity_twoK2_le μ hUsymm)

/-- Weighted homomorphism density bound for graphs containing an induced `P_4`. -/
theorem abs_weightedHomDensity_le_of_hasInducedP4 {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (hF : HasInducedP4 F) {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    |weightedHomDensity μ F U f| ≤ 16 * (kernelCutNorm μ U) ^ 2 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, nac, nad, nbd⟩ := hF
  exact abs_weightedHomDensity_le_of_induced μ hUsymm hUbdd
    (finFourEmbedding a b c d hab hac had hbc hbd hcd)
    (finFourEmbedding_adj_iff hab hac had hbc hbd hcd
      (iff_of_true eab (by decide)) (iff_of_false nac (by decide)) (iff_of_false nad (by decide))
      (iff_of_true ebc (by decide)) (iff_of_false nbd (by decide)) (iff_of_true ecd (by decide)))
    hf (abs_weightedHomDensity_p4_le μ hUsymm hUbdd)

/-- Weighted homomorphism density bound for graphs containing an induced `C_4`. -/
theorem abs_weightedHomDensity_le_of_hasInducedC4 {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (hF : HasInducedC4 F) {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    |weightedHomDensity μ F U f| ≤
      8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda, nac, nbd⟩ := hF
  exact abs_weightedHomDensity_le_of_induced μ hUsymm hUbdd
    (finFourEmbedding a b c d hab hac had hbc hbd hcd)
    (finFourEmbedding_adj_iff hab hac had hbc hbd hcd
      (iff_of_true eab (by decide)) (iff_of_false nac (by decide))
      (iff_of_true eda.symm (by decide)) (iff_of_true ebc (by decide))
      (iff_of_false nbd (by decide)) (iff_of_true ecd (by decide)))
    hf (abs_weightedHomDensity_c4_le μ hUsymm hUbdd)

/-- Pattern-density bounds for graphs containing an induced `P_4`, `2K_2`, or `C_4`. -/
theorem lemma_patterns {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : V → Ω → ℝ) (hf : ∀ v x, |f v x| ≤ 1) :
    (HasInducedP4 F ∨ HasInducedTwoK2 F →
      |weightedHomDensity μ F U f| ≤ 16 * (kernelCutNorm μ U) ^ 2) ∧
    (HasInducedC4 F →
      |weightedHomDensity μ F U f| ≤
        8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ)) :=
  ⟨fun h ↦ h.elim
      (fun hp ↦ abs_weightedHomDensity_le_of_hasInducedP4 μ hUsymm hUbdd hp hf)
      (fun hk ↦ abs_weightedHomDensity_le_of_hasInducedTwoK2 μ hUsymm hUbdd hk hf),
    fun hc ↦ abs_weightedHomDensity_le_of_hasInducedC4 μ hUsymm hUbdd hc hf⟩

end FiniteProbability

end Papers.arxiv_2610_39317

end
