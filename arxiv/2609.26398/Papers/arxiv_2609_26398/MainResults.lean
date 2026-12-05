module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Müller, "Weighted universal
   Value-at-Risk Superadditivity for discrete distributions", arXiv:2609.26398,
   https://arxiv.org/abs/2609.26398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26398.DMinus
public import Papers.arxiv_2609_26398.WUVS

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Main Impossibility Theorem for $\mathcal{D}^-$ and the St. Petersburg Witness

This module completes the formalization of the main results of Alfred Müller,
*"Weighted universal Value-at-Risk Superadditivity for discrete distributions"*
(`arXiv:2609.26398`), proved under standard Lean axioms:

1. **Equivalence of i.i.d. $\mathrm{WUVS}$ with $\mathcal{D}^-$ and monotone convex preservation**:
   `hasWUVS_iid_iff_inDMinus` and `hasWUVS_pair_iid_iff_inDMinus` identifying weighted universal
   Value-at-Risk superadditivity for independent identically distributed vectors with membership in
   $\mathcal{D}^-$, equal-weight $\mathrm{UVS}$ characterizations
   `hasUVS_identDistrib_iff_stochasticallyLe_uniform_sum` and
   `hasUVS_pair_identDistrib_iff_stochasticallyLe_avg`, monotone convex preservation
   `InDMinus.comp_monotone_convex`, and its specialization
   `inDMinus_comp_monotone_convex_cauchyMeasure` to monotone convex transformations of Cauchy laws.
2. **Impossibility of $\mathcal{D}^-$ for non-degenerate discrete distributions**:
   `not_inDMinus_of_discrete_nondegenerate` establishing that no non-degenerate discrete real-valued
   random variable belongs to $\mathcal{D}^-$, together with cumulative distribution function
   restatements `not_mem_dMinus_sublevelCdf_of_discrete_nondegenerate` and
   `not_mem_dMinus_cdf_map_of_discrete_nondegenerate`, i.i.d. $\mathrm{WUVS}$ failure
   `not_hasWUVS_iid_of_discrete_nondegenerate`, and existential convex-combination failure
   `exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate` resolving the open problem
   of Müller (2025).
3. **Intended-domain infinite-mean discrete witness — the St. Petersburg lottery**:
   explicit probability mass function `stPetersburgPMF`, probability measure `stPetersburgMeasure`,
   payoff `stPetersburgPayoff` ($P(X = 2^{n+1}) = 2^{-(n+1)}$), and i.i.d. product pair
   `stPetersburgPairMeasure`, proving discreteness (`isDiscreteEnumeration_stPetersburg`,
   `isDiscreteRV_stPetersburg`), non-degeneracy (`isNonDegenerate_stPetersburg`), infinite mean
   (`lintegral_stPetersburgPayoff_eq_top`, `not_integrable_stPetersburg`), failure of
   $\mathrm{WUVS}$ (`not_hasWUVS_stPetersburg_pair`) and $\mathcal{D}^-$
   (`not_inDMinus_stPetersburg`), and validity of unweighted $\mathrm{UVS}$
   (`hasUVS_stPetersburg_pair`).

## Main declarations

* `Papers.«arxiv-2609.26398».hasWUVS_iid_iff_inDMinus`,
  `Papers.«arxiv-2609.26398».hasWUVS_pair_iid_iff_inDMinus`,
  `Papers.«arxiv-2609.26398».hasUVS_pair_identDistrib_iff_stochasticallyLe_avg`,
  `Papers.«arxiv-2609.26398».InDMinus.comp_monotone_convex`,
  `Papers.«arxiv-2609.26398».inDMinus_comp_monotone_convex_cauchyMeasure`.
* `Papers.«arxiv-2609.26398».not_inDMinus_of_discrete_nondegenerate`,
  `Papers.«arxiv-2609.26398».not_mem_dMinus_sublevelCdf_of_discrete_nondegenerate`,
  `Papers.«arxiv-2609.26398».not_hasWUVS_iid_of_discrete_nondegenerate`,
  `Papers.«arxiv-2609.26398».exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate`.
* `Papers.«arxiv-2609.26398».stPetersburgPMF`,
  `Papers.«arxiv-2609.26398».stPetersburgMeasure`,
  `Papers.«arxiv-2609.26398».stPetersburgPayoff`,
  `Papers.«arxiv-2609.26398».stPetersburgPairMeasure`,
  `Papers.«arxiv-2609.26398».stPetersburgFst`,
  `Papers.«arxiv-2609.26398».stPetersburgSnd`.
* `Papers.«arxiv-2609.26398».isDiscreteEnumeration_stPetersburg`,
  `Papers.«arxiv-2609.26398».isDiscreteRV_stPetersburg`,
  `Papers.«arxiv-2609.26398».isNonDegenerate_stPetersburg`,
  `Papers.«arxiv-2609.26398».lintegral_stPetersburgPayoff_eq_top`,
  `Papers.«arxiv-2609.26398».not_integrable_stPetersburg`,
  `Papers.«arxiv-2609.26398».not_hasWUVS_stPetersburg_pair`,
  `Papers.«arxiv-2609.26398».not_inDMinus_stPetersburg`,
  `Papers.«arxiv-2609.26398».hasUVS_stPetersburg_pair`.

## Source correspondence

* Abstract and Section 1, resolution of the open problem of Müller (2025) on discrete distributions
  in $\mathcal{D}^-$ (`inf-mean-discrete-arxiv.tex`, lines 119–121, 144–148):
  `not_inDMinus_of_discrete_nondegenerate`,
  `exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate`.
* Section 1, monotone convex transformations of Cauchy distributions in $\mathcal{D}^-$ citing
  Müller (2025) (`inf-mean-discrete-arxiv.tex`, line 141):
  `InDMinus.comp_monotone_convex`, `inDMinus_comp_monotone_convex_cauchyMeasure`.
* Section 2, St. Petersburg lottery contrast between $\mathrm{WUVS}$ and $\mathrm{UVS}$ citing
  Example 2 of Chen, Lin, and Wang (2026) (`inf-mean-discrete-arxiv.tex`, lines 178–185):
  `stPetersburgPMF`, `stPetersburgMeasure`, `stPetersburgPayoff`, `not_integrable_stPetersburg`,
  `not_hasWUVS_stPetersburg_pair`, `hasUVS_stPetersburg_pair`, `stPetersburg_summary`.
* Section 2, equivalence of i.i.d. $\mathrm{WUVS}$ with $\mathcal{D}^-$
  (`inf-mean-discrete-arxiv.tex`, lines 219–223):
  `hasWUVS_iid_iff_inDMinus`, `hasWUVS_pair_iid_iff_inDMinus`.
* Section 2, Theorem 2.3 (`\label{th:main}`, `inf-mean-discrete-arxiv.tex`, lines 225–231):
  `not_inDMinus_of_discrete_nondegenerate`, `not_mem_dMinus_sublevelCdf_of_discrete_nondegenerate`,
  `not_inDMinus_stPetersburg`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_26398

/-! ### 1. Equivalence of i.i.d. WUVS with $\mathcal{D}^-$ and Monotone Convex Preservation -/

section IidEquivalenceAndConvexPreservation

private theorem iIndepFun_pair_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} :
    ProbabilityTheory.iIndepFun ![X, Y] P ↔ ProbabilityTheory.IndepFun X Y P := by
  refine ⟨fun h ↦ h.indepFun (by decide : (0 : Fin 2) ≠ 1), fun hind ↦ ?_⟩
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s f' hs
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hs_eq : s = {0, 1} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hs_eq
    rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair (by decide)]
    exact hind.meas_inter (hs 0 (by simp)) (hs 1 (by simp))
  · have hs_eq : s = {0} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hs_eq
    simp
  · have hs_eq : s = {1} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hs_eq
    simp
  · have hs_eq : s = ∅ := by ext k; fin_cases k <;> simp [h0, h1]
    subst hs_eq
    simp

/-- For `2 ≤ n` and an independent identically distributed family `X : Fin n → Ω → ℝ` on a
probability space `(Ω, P)`, weighted universal Value-at-Risk superadditivity `HasWUVS P X` holds
if and only if `InDMinus P (X i₀)` holds. -/
theorem hasWUVS_iid_iff_inDMinus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    HasWUVS P X ↔ InDMinus P (X i₀) := by
  rw [hasWUVS_iff, inDMinus_iff_rvValueAtRisk_sum_le_of_iid hn hind hid]
  exact ⟨fun h θ hθ p hp ↦ h p hp θ hθ, fun h p hp θ hθ ↦ h θ hθ p hp⟩

/-- Two-variable specialization of `hasWUVS_iid_iff_inDMinus`: for independent identically
distributed random variables `X` and `Y` on `(Ω, P)`, `HasWUVS P ![X, Y]` holds if and only if
`InDMinus P X` holds. -/
theorem hasWUVS_pair_iid_iff_inDMinus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hind : ProbabilityTheory.IndepFun X Y P)
    (hid : ProbabilityTheory.IdentDistrib X Y P P) :
    HasWUVS P ![X, Y] ↔ InDMinus P X := by
  have hid_vec : ∀ i : Fin 2, ProbabilityTheory.IdentDistrib (![X, Y] i) (![X, Y] 0) P P :=
    Fin.forall_fin_two.mpr ⟨ProbabilityTheory.IdentDistrib.refl hid.aemeasurable_fst, hid.symm⟩
  exact hasWUVS_iid_iff_inDMinus (n := 2) le_rfl (iIndepFun_pair_iff.mpr hind) (i₀ := 0) hid_vec

/-- For `1 ≤ n` and identically distributed components `X : Fin n → Ω → ℝ` on `(Ω, P)`, unweighted
universal Value-at-Risk superadditivity `HasUVS P X` holds if and only if `X i₀` is dominated in the
usual stochastic order by the equally weighted portfolio `∑ i, uniformWeight n i * X i`. -/
theorem hasUVS_identDistrib_iff_stochasticallyLe_uniform_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    HasUVS P X ↔ StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, uniformWeight n i * X i ω) := by
  have hXi₀ : AEMeasurable (X i₀) P := (hid i₀).aemeasurable_snd
  have hsum : AEMeasurable (fun ω ↦ ∑ i, uniformWeight n i * X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hid i).aemeasurable_fst).const_mul (uniformWeight n i)
  rw [hasUVS_iff_uniformWeight hn, stochasticallyLe_iff_rvValueAtRisk_le hXi₀ hsum]
  exact forall₂_congr fun p hp ↦ by
    rw [sum_rvValueAtRisk_mul_eq_of_identDistrib (uniformWeight_mem_simplex hn) hp hid]

/-- Two-variable specialization of `hasUVS_identDistrib_iff_stochasticallyLe_uniform_sum`: for
identically distributed random variables `X` and `Y` on `(Ω, P)`, `HasUVS P ![X, Y]` holds if and
only if `X` is stochastically dominated by the equal-weight average `(X + Y) / 2`. -/
theorem hasUVS_pair_identDistrib_iff_stochasticallyLe_avg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hid : ProbabilityTheory.IdentDistrib X Y P P) :
    HasUVS P ![X, Y] ↔ StochasticallyLe P P X (fun ω ↦ (X ω + Y ω) / 2) := by
  have hid_vec : ∀ i : Fin 2, ProbabilityTheory.IdentDistrib (![X, Y] i) (![X, Y] 0) P P :=
    Fin.forall_fin_two.mpr ⟨ProbabilityTheory.IdentDistrib.refl hid.aemeasurable_fst, hid.symm⟩
  rw [hasUVS_identDistrib_iff_stochasticallyLe_uniform_sum (n := 2) (by decide) (i₀ := 0) hid_vec]
  have havg : (fun ω ↦ ∑ i : Fin 2, uniformWeight 2 i * (![X, Y] i ω)) =
      fun ω ↦ (X ω + Y ω) / 2 := by
    ext ω
    simp only [Fin.sum_univ_two, uniformWeight_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [Matrix.cons_val_zero, havg]

/-- Preservation of `InDMinus` under monotone convex transformations on `ℝ`: if `X : Ω → ℝ` is
`P`-almost everywhere measurable and belongs to $\mathcal{D}^-$ (`InDMinus P X`), and `f : ℝ → ℝ`
is monotone and convex on `Set.univ`, then `ω ↦ f (X ω)` also belongs to $\mathcal{D}^-$. -/
theorem InDMinus.comp_monotone_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hd : InDMinus P X)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f) :
    InDMinus P (fun ω ↦ f (X ω)) := by
  let μ : Measure ℝ := P.map X
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let Q : Measure (ℝ × ℝ) := μ.prod μ
  have hfst_law : ProbabilityTheory.HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ Q :=
    (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  have hsnd_law : ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ Q :=
    (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw
  have hind_prod : ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd Q :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hid_prod : ProbabilityTheory.IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) Prod.snd Q Q :=
    hfst_law.identDistrib hsnd_law
  have hid_X_fst : ProbabilityTheory.IdentDistrib X (Prod.fst : ℝ × ℝ → ℝ) P Q :=
    ⟨hX, measurable_fst.aemeasurable, hfst_law.map_eq.symm⟩
  have hwuvs : HasWUVS Q ![Prod.fst, Prod.snd] :=
    (hasWUVS_pair_iid_iff_inDMinus hind_prod hid_prod).mpr (hd.of_identDistrib hid_X_fst)
  have hmeas_pair : ∀ i : Fin 2, AEMeasurable (![Prod.fst, Prod.snd] i) Q :=
    Fin.forall_fin_two.mpr ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable⟩
  have hwuvs_f : HasWUVS Q ![fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2] := by
    have hcomp := hwuvs.comp_monotone_convex hmeas_pair (f := fun _ ↦ f)
      (fun _ ↦ hf_mono) (fun _ ↦ hf_conv)
    have heq : (fun i (p : ℝ × ℝ) ↦ f (![Prod.fst, Prod.snd] i p)) =
        ![fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2] := by
      ext i p; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hf_meas : Measurable f :=
    (continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)).measurable
  have hind_f : ProbabilityTheory.IndepFun (fun p : ℝ × ℝ ↦ f p.1) (fun p : ℝ × ℝ ↦ f p.2) Q :=
    hind_prod.comp hf_meas hf_meas
  have hid_f : ProbabilityTheory.IdentDistrib (fun p : ℝ × ℝ ↦ f p.1)
      (fun p : ℝ × ℝ ↦ f p.2) Q Q := hid_prod.comp hf_meas
  have hd_f : InDMinus Q (fun p : ℝ × ℝ ↦ f p.1) :=
    (hasWUVS_pair_iid_iff_inDMinus hind_f hid_f).mp hwuvs_f
  exact hd_f.of_identDistrib (hid_X_fst.symm.comp hf_meas)

/-- Every monotone convex transformation `ω ↦ f (X ω)` of a Cauchy random variable `X` with law
`ProbabilityTheory.cauchyMeasure m γ` belongs to $\mathcal{D}^-$. -/
theorem inDMinus_comp_monotone_convex_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {γ : ℝ≥0}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.cauchyMeasure m γ) P)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f) :
    InDMinus P (fun ω ↦ f (X ω)) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (inDMinus_of_hasLaw_cauchyMeasure hX).comp_monotone_convex hX.aemeasurable hf_mono hf_conv

/-- Nondecreasing affine transformations `ω ↦ a * X ω + b` (`0 ≤ a`) preserve `InDMinus`. -/
theorem InDMinus.comp_nonneg_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hd : InDMinus P X)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    InDMinus P (fun ω ↦ a * X ω + b) := by
  refine hd.comp_monotone_convex hX
    (fun _ _ h ↦ add_le_add_left (mul_le_mul_of_nonneg_left h ha) b)
    ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination -b * huv)

/-- Invariance of `InDMinus` under strictly increasing affine transformations `ω ↦ a * X ω + b`
with `0 < a`. -/
theorem inDMinus_pos_affine_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    InDMinus P (fun ω ↦ a * X ω + b) ↔ InDMinus P X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_nonneg_affine hX ha.le b⟩
  have hX' : AEMeasurable (fun ω ↦ a * X ω + b) P := (hX.const_mul a).add_const b
  have hinv := h.comp_nonneg_affine hX' (inv_pos.mpr ha).le (-a⁻¹ * b)
  have heq : (fun ω ↦ a⁻¹ * (a * X ω + b) + -a⁻¹ * b) = X := by
    ext ω
    field_simp [ha.ne']
    ring
  rwa [heq] at hinv

end IidEquivalenceAndConvexPreservation

/-! ### 2. Impossibility of $\mathcal{D}^-$ for Non-Degenerate Discrete Random Variables -/

section MainImpossibilityTheorem

private theorem prod_map_real_atom_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (a b : ℝ) :
    ((P.map X).prod (P.map X)).real {p : ℝ × ℝ | p.1 = a ∧ p.2 = b} =
      P.real {ω | X ω = a} * P.real {ω | X ω = b} := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hset : {p : ℝ × ℝ | p.1 = a ∧ p.2 = b} = ({a} : Set ℝ) ×ˢ ({b} : Set ℝ) := by
    ext ⟨u, v⟩
    simp
  have hmap : ∀ c : ℝ, (P.map X) {c} = P {ω | X ω = c} := fun c ↦
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton c)
  rw [hset, measureReal_def, Measure.prod_prod, hmap a, hmap b, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]

/-- Non-degenerate discrete random variables never belong to $\mathcal{D}^-$: for any probability
measure `P` and any real-valued random variable `X : Ω → ℝ` that is non-degenerate
(`IsNonDegenerate P X`) and discrete (`IsDiscreteRV P X`), `¬ InDMinus P X`. -/
theorem not_inDMinus_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hnd : IsNonDegenerate P X) (hd : IsDiscreteRV P X) :
    ¬ InDMinus P X := by
  intro hdX
  obtain ⟨I, x, i, hEnum, hi, hi1⟩ := hd.exists_consecutive_of_nondegenerate hnd
  have hX : AEMeasurable X P := hEnum.aemeasurable
  let μ : Measure ℝ := P.map X
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let Q : Measure (ℝ × ℝ) := μ.prod μ
  let X₁ : ℝ × ℝ → ℝ := Prod.fst
  let X₂ : ℝ × ℝ → ℝ := Prod.snd
  have hfst_law : ProbabilityTheory.HasLaw X₁ μ Q :=
    (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  have hsnd_law : ProbabilityTheory.HasLaw X₂ μ Q :=
    (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw
  have hind : ProbabilityTheory.IndepFun X₁ X₂ Q :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hid₁₂ : ProbabilityTheory.IdentDistrib X₁ X₂ Q Q := hfst_law.identDistrib hsnd_law
  have hid₁ : ProbabilityTheory.IdentDistrib X X₁ P Q :=
    ⟨hX, measurable_fst.aemeasurable, hfst_law.map_eq.symm⟩
  have hid₂ : ProbabilityTheory.IdentDistrib X X₂ P Q :=
    ⟨hX, measurable_snd.aemeasurable, hsnd_law.map_eq.symm⟩
  have hEnum₁ : IsDiscreteEnumeration Q X₁ I x := hEnum.of_identDistrib hid₁
  have hEnum₂ : IsDiscreteEnumeration Q X₂ I x := hEnum.of_identDistrib hid₂
  have h10 : 0 < Q.real {p | X₁ p = x (i + 1) ∧ X₂ p = x i} := by
    change 0 < ((P.map X).prod (P.map X)).real {p : ℝ × ℝ | p.1 = x (i + 1) ∧ p.2 = x i}
    rw [prod_map_real_atom_eq hX]
    exact mul_pos (hEnum.atom_pos hi1) (hEnum.atom_pos hi)
  have h01 : 0 < Q.real {p | X₁ p = x i ∧ X₂ p = x (i + 1)} := by
    change 0 < ((P.map X).prod (P.map X)).real {p : ℝ × ℝ | p.1 = x i ∧ p.2 = x (i + 1)}
    rw [prod_map_real_atom_eq hX]
    exact mul_pos (hEnum.atom_pos hi) (hEnum.atom_pos hi1)
  have hnot_wuvs : ¬ HasWUVS Q ![X₁, X₂] :=
    not_hasWUVS_of_discrete hEnum₁ hEnum₂ hi hi1 hi hi1 h10 h01
  exact hnot_wuvs ((hasWUVS_pair_iid_iff_inDMinus hind hid₁₂).mpr (hdX.of_identDistrib hid₁))

/-- Cumulative-distribution-function restatement of `not_inDMinus_of_discrete_nondegenerate` in
terms of `ProbabilityTheory.sublevelCdf P X`. -/
theorem not_mem_dMinus_sublevelCdf_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hnd : IsNonDegenerate P X) (hd : IsDiscreteRV P X) :
    ProbabilityTheory.sublevelCdf P X ∉ dMinus := by
  rw [← inDMinus_iff]
  exact not_inDMinus_of_discrete_nondegenerate hnd hd

/-- Pushforward cumulative-distribution-function restatement of
`not_inDMinus_of_discrete_nondegenerate` in terms of `ProbabilityTheory.cdf (P.map X)`. -/
theorem not_mem_dMinus_cdf_map_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hnd : IsNonDegenerate P X) (hd : IsDiscreteRV P X) :
    (ProbabilityTheory.cdf (P.map X) : ℝ → ℝ) ∉ dMinus := by
  rw [← inDMinus_iff_cdf_map_mem hd.aemeasurable]
  exact not_inDMinus_of_discrete_nondegenerate hnd hd

/-- For `2 ≤ n`, no independent identically distributed vector `X : Fin n → Ω → ℝ` of
non-degenerate discrete random variables satisfies weighted universal Value-at-Risk
superadditivity. -/
theorem not_hasWUVS_iid_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hnd : IsNonDegenerate P (X i₀)) (hd : IsDiscreteRV P (X i₀)) :
    ¬ HasWUVS P X := by
  rw [hasWUVS_iid_iff_inDMinus hn hind hid]
  exact not_inDMinus_of_discrete_nondegenerate hnd hd

/-- For `2 ≤ n` and any independent identically distributed family `X : Fin n → Ω → ℝ` of
non-degenerate discrete random variables, there exists a convex weight vector `θ ∈ simplex n`
such that `∑ i, θ i * X i` fails to stochastically dominate `X i₀`. -/
theorem exists_simplex_not_stochasticallyLe_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (hnd : IsNonDegenerate P (X i₀)) (hd : IsDiscreteRV P (X i₀)) :
    ∃ θ ∈ simplex n, ¬ StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) := by
  by_contra! hall
  exact not_inDMinus_of_discrete_nondegenerate hnd hd
    ((inDMinus_iff_stochasticallyLe_sum_of_iid hn hind hid).mpr hall)

/-- For any independent identically distributed pair `(X, Y)` of non-degenerate discrete random
variables on `(Ω, P)`, there exists a convex weight `ε ∈ [0, 1]` such that `(1 - ε) * X + ε * Y`
fails to stochastically dominate `X`. -/
theorem exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hnd : IsNonDegenerate P X) (hd : IsDiscreteRV P X)
    (hind : ProbabilityTheory.IndepFun X Y P)
    (hid : ProbabilityTheory.IdentDistrib X Y P P) :
    ∃ ε ∈ Set.Icc (0 : ℝ) 1,
      ¬ StochasticallyLe P P X (fun ω ↦ (1 - ε) * X ω + ε * Y ω) := by
  by_contra! hall
  have hid_vec : ∀ i : Fin 2, ProbabilityTheory.IdentDistrib (![X, Y] i) (![X, Y] 0) P P :=
    Fin.forall_fin_two.mpr ⟨ProbabilityTheory.IdentDistrib.refl hid.aemeasurable_fst, hid.symm⟩
  have hin : InDMinus P (![X, Y] 0) :=
    (inDMinus_iff_stochasticallyLe_sum_of_iid (n := 2) le_rfl
      (iIndepFun_pair_iff.mpr hind) (i₀ := 0) hid_vec).mpr fun θ hθ ↦ by
        have hθ1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := (mem_simplex_iff.mp hθ).1 1
        have hsum : θ 0 + θ 1 = 1 := by
          simpa only [Fin.sum_univ_two] using sum_eq_one_of_mem_simplex hθ
        have hθ0 : θ 0 = 1 - θ 1 := by linarith
        have hfun : (fun ω ↦ ∑ i : Fin 2, θ i * (![X, Y] i ω)) =
            fun ω ↦ (1 - θ 1) * X ω + θ 1 * Y ω := by
          ext ω
          simp [Fin.sum_univ_two, hθ0]
        rw [Matrix.cons_val_zero, hfun]
        exact hall (θ 1) hθ1
  exact not_inDMinus_of_discrete_nondegenerate hnd hd hin

end MainImpossibilityTheorem

/-! ### 3. Intended-Domain Infinite-Mean Witness: The St. Petersburg Lottery -/

section StPetersburgLottery

/-- The St. Petersburg point masses `(1 / 2) ^ (n + 1)` sum to `1` in `ℝ≥0∞`. -/
theorem hasSum_stPetersburg :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  have hrewrite : (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) =
      fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
    ext n
    rw [one_div, pow_succ']
  rw [hrewrite, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    nth_rw 1 [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)
  rw [hsub, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Probability mass function of the St. Petersburg lottery on `ℕ`, assigning probability mass
`(1 / 2) ^ (n + 1)` to index `n : ℕ` (corresponding to `k = n + 1 ≥ 1`). -/
noncomputable def stPetersburgPMF : PMF ℕ :=
  ⟨fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1), hasSum_stPetersburg⟩

/-- Definitional unfolding of `stPetersburgPMF`. -/
theorem stPetersburgPMF_def :
    stPetersburgPMF = ⟨fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1), hasSum_stPetersburg⟩ := by rfl

/-- Pointwise mass evaluation of `stPetersburgPMF` at `n : ℕ`. -/
@[simp, grind =]
theorem stPetersburgPMF_apply (n : ℕ) :
    stPetersburgPMF n = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by rfl

/-- Probability measure on `ℕ` induced by `stPetersburgPMF`. -/
noncomputable def stPetersburgMeasure : Measure ℕ :=
  stPetersburgPMF.toMeasure

/-- Definitional unfolding of `stPetersburgMeasure`. -/
theorem stPetersburgMeasure_def :
    stPetersburgMeasure = stPetersburgPMF.toMeasure := by rfl

/-- `stPetersburgMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureStPetersburgMeasure :
    IsProbabilityMeasure stPetersburgMeasure :=
  PMF.toMeasure.isProbabilityMeasure stPetersburgPMF

/-- Payoff random variable `n ↦ 2 ^ (n + 1)` of the St. Petersburg lottery on `ℕ`. -/
def stPetersburgPayoff (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `stPetersburgPayoff`. -/
theorem stPetersburgPayoff_def :
    stPetersburgPayoff = fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) := by rfl

/-- Pointwise evaluation of `stPetersburgPayoff` at `n : ℕ`. -/
@[simp, grind =]
theorem stPetersburgPayoff_apply (n : ℕ) :
    stPetersburgPayoff n = (2 : ℝ) ^ (n + 1) := by rfl

/-- Product probability measure `stPetersburgMeasure.prod stPetersburgMeasure` on `ℕ × ℕ` modeling
an independent identically distributed pair of St. Petersburg payoffs. -/
noncomputable def stPetersburgPairMeasure : Measure (ℕ × ℕ) :=
  stPetersburgMeasure.prod stPetersburgMeasure

/-- Definitional unfolding of `stPetersburgPairMeasure`. -/
theorem stPetersburgPairMeasure_def :
    stPetersburgPairMeasure = stPetersburgMeasure.prod stPetersburgMeasure := by rfl

/-- `stPetersburgPairMeasure` is a probability measure on `ℕ × ℕ`. -/
instance instIsProbabilityMeasureStPetersburgPairMeasure :
    IsProbabilityMeasure stPetersburgPairMeasure := by
  rw [stPetersburgPairMeasure_def]
  infer_instance

/-- First coordinate payoff `(n₁, n₂) ↦ 2 ^ (n₁ + 1)` on `(ℕ × ℕ, stPetersburgPairMeasure)`. -/
def stPetersburgFst (p : ℕ × ℕ) : ℝ :=
  stPetersburgPayoff p.1

/-- Definitional unfolding of `stPetersburgFst`. -/
theorem stPetersburgFst_def :
    stPetersburgFst = fun p : ℕ × ℕ ↦ stPetersburgPayoff p.1 := by rfl

/-- Pointwise evaluation of `stPetersburgFst`. -/
@[simp, grind =]
theorem stPetersburgFst_apply (p : ℕ × ℕ) :
    stPetersburgFst p = stPetersburgPayoff p.1 := by rfl

/-- Second coordinate payoff `(n₁, n₂) ↦ 2 ^ (n₂ + 1)` on `(ℕ × ℕ, stPetersburgPairMeasure)`. -/
def stPetersburgSnd (p : ℕ × ℕ) : ℝ :=
  stPetersburgPayoff p.2

/-- Definitional unfolding of `stPetersburgSnd`. -/
theorem stPetersburgSnd_def :
    stPetersburgSnd = fun p : ℕ × ℕ ↦ stPetersburgPayoff p.2 := by rfl

/-- Pointwise evaluation of `stPetersburgSnd`. -/
@[simp, grind =]
theorem stPetersburgSnd_apply (p : ℕ × ℕ) :
    stPetersburgSnd p = stPetersburgPayoff p.2 := by rfl

/-- Exact singleton mass of `stPetersburgMeasure` in `ℝ≥0∞`. -/
theorem stPetersburgMeasure_singleton (n : ℕ) :
    stPetersburgMeasure {n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [stPetersburgMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    stPetersburgPMF_apply]

/-- Exact real singleton probability `stPetersburgMeasure.real {n} = (1 / 2) ^ (n + 1)`. -/
theorem stPetersburgMeasure_real_singleton (n : ℕ) :
    stPetersburgMeasure.real {n} = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [measureReal_def, stPetersburgMeasure_singleton, ENNReal.toReal_pow]
  norm_num

/-- Every St. Petersburg payoff is at least `2`. -/
theorem two_le_stPetersburgPayoff (n : ℕ) : 2 ≤ stPetersburgPayoff n := by
  rw [stPetersburgPayoff_apply]
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  linarith

/-- Strict monotonicity of `stPetersburgPayoff : ℕ → ℝ`. -/
theorem stPetersburgPayoff_strictMono : StrictMono stPetersburgPayoff :=
  fun _ _ hmn ↦ (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (Nat.add_lt_add_right hmn 1)

/-- Injectivity of `stPetersburgPayoff : ℕ → ℝ`. -/
theorem stPetersburgPayoff_injective : Function.Injective stPetersburgPayoff :=
  stPetersburgPayoff_strictMono.injective

private theorem preimage_stPetersburgPayoff_pow_succ (n : ℕ) :
    {m : ℕ | stPetersburgPayoff m = (2 : ℝ) ^ (n + 1)} = {n} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← stPetersburgPayoff_apply]
  exact stPetersburgPayoff_injective.eq_iff

/-- Explicit integer-indexed discrete enumeration of `stPetersburgPayoff` over `{k : ℤ | 1 ≤ k}`
with atom sequence `k ↦ 2 ^ k.toNat`. -/
theorem isDiscreteEnumeration_stPetersburg :
    IsDiscreteEnumeration stPetersburgMeasure stPetersburgPayoff
      {k : ℤ | 1 ≤ k} (fun k ↦ (2 : ℝ) ^ k.toNat) := by
  refine isDiscreteEnumeration_iff.mpr ⟨Measurable.of_discrete.aemeasurable, ?_, ?_, ?_⟩
  · intro i (hi : 1 ≤ i) j (hj : 1 ≤ j) hij
    have hlt : i.toNat < j.toNat := by omega
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hlt
  · intro k (hk : 1 ≤ k)
    let n : ℕ := (k - 1).toNat
    have htoNat : k.toNat = n + 1 := by dsimp only [n]; omega
    rw [htoNat, preimage_stPetersburgPayoff_pow_succ n, stPetersburgMeasure_real_singleton]
    positivity
  · let e : ℕ ≃ {k : ℤ | 1 ≤ k} :=
      { toFun := fun n ↦ ⟨(n : ℤ) + 1, show 1 ≤ (n : ℤ) + 1 by omega⟩
        invFun := fun i ↦ (i.1 - 1).toNat
        left_inv := fun n ↦ by dsimp only; omega
        right_inv := fun i ↦ Subtype.ext (by have hi : 1 ≤ i.1 := i.2; dsimp only; omega) }
    rw [← e.tsum_eq]
    have hterm : ∀ n : ℕ,
        stPetersburgMeasure.real
          {m : ℕ | stPetersburgPayoff m = (2 : ℝ) ^ (e n).1.toNat} =
            (stPetersburgPMF n).toReal := fun n ↦ by
      have htoNat : (e n).1.toNat = n + 1 := by
        change ((n : ℤ) + 1).toNat = n + 1
        omega
      rw [htoNat, preimage_stPetersburgPayoff_pow_succ n, stPetersburgMeasure_real_singleton,
        stPetersburgPMF_apply, ENNReal.toReal_pow]
      norm_num
    simp_rw [hterm]
    rw [← ENNReal.tsum_toReal_eq stPetersburgPMF.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]

/-- The St. Petersburg payoff `stPetersburgPayoff` is a discrete random variable under
`stPetersburgMeasure`. -/
theorem isDiscreteRV_stPetersburg :
    IsDiscreteRV stPetersburgMeasure stPetersburgPayoff :=
  isDiscreteRV_iff.mpr ⟨{k : ℤ | 1 ≤ k}, fun k ↦ (2 : ℝ) ^ k.toNat,
    isDiscreteEnumeration_stPetersburg⟩

/-- The St. Petersburg payoff `stPetersburgPayoff` is non-degenerate under
`stPetersburgMeasure`. -/
theorem isNonDegenerate_stPetersburg :
    IsNonDegenerate stPetersburgMeasure stPetersburgPayoff := by
  rw [isNonDegenerate_iff]
  intro c
  have h0 : stPetersburgMeasure.real {0} = 1 / 2 := by
    simpa using stPetersburgMeasure_real_singleton 0
  rcases eq_or_ne c 2 with rfl | hc2
  · have hset : {n : ℕ | stPetersburgPayoff n = 2} = {0} := by
      simpa using preimage_stPetersburgPayoff_pow_succ 0
    rw [hset, h0]
    norm_num
  · have hsub : {n : ℕ | stPetersburgPayoff n = c} ⊆ ({0} : Set ℕ)ᶜ := fun n hn hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hc2 (by simpa using hn.symm)
    have hle := (measureReal_mono (μ := stPetersburgMeasure) hsub).trans_eq
      (probReal_compl_eq_one_sub (measurableSet_singleton 0))
    linarith

/-- Infinite-mean divergence of the St. Petersburg lottery: the lower Lebesgue integral of
`stPetersburgPayoff` under `stPetersburgMeasure` equals `⊤`. -/
theorem lintegral_stPetersburgPayoff_eq_top :
    ∫⁻ n, ENNReal.ofReal (stPetersburgPayoff n) ∂stPetersburgMeasure = ⊤ := by
  rw [lintegral_countable']
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (stPetersburgPayoff n) * stPetersburgMeasure {n} = 1 := fun n ↦ by
    rw [stPetersburgPayoff_apply, stPetersburgMeasure_singleton,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← mul_pow]
    have hmul : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [hmul, one_pow]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The St. Petersburg payoff is not integrable (`¬ Integrable`) under `stPetersburgMeasure`. -/
theorem not_integrable_stPetersburg :
    ¬ Integrable stPetersburgPayoff stPetersburgMeasure := by
  intro hInt
  have hle := lintegral_ofReal_le_lintegral_eNorm (μ := stPetersburgMeasure) stPetersburgPayoff
  rw [lintegral_stPetersburgPayoff_eq_top, top_le_iff] at hle
  exact hInt.2.ne hle

/-- Independence of `stPetersburgFst` and `stPetersburgSnd` under `stPetersburgPairMeasure`. -/
theorem indepFun_stPetersburgFst_snd :
    ProbabilityTheory.IndepFun stPetersburgFst stPetersburgSnd stPetersburgPairMeasure := by
  rw [stPetersburgPairMeasure_def, stPetersburgFst_def, stPetersburgSnd_def]
  exact ProbabilityTheory.indepFun_prod Measurable.of_discrete Measurable.of_discrete

/-- `stPetersburgPayoff` on `(ℕ, stPetersburgMeasure)` and `stPetersburgFst` on
`(ℕ × ℕ, stPetersburgPairMeasure)` are identically distributed. -/
theorem identDistrib_stPetersburgPayoff_fst :
    ProbabilityTheory.IdentDistrib stPetersburgPayoff stPetersburgFst
      stPetersburgMeasure stPetersburgPairMeasure := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : stPetersburgFst = stPetersburgPayoff ∘ Prod.fst := rfl
  rw [stPetersburgPairMeasure_def, hcomp,
    ← Measure.map_map Measurable.of_discrete measurable_fst,
    (MeasureTheory.measurePreserving_fst
      (μ := stPetersburgMeasure) (ν := stPetersburgMeasure)).map_eq]

/-- `stPetersburgPayoff` on `(ℕ, stPetersburgMeasure)` and `stPetersburgSnd` on
`(ℕ × ℕ, stPetersburgPairMeasure)` are identically distributed. -/
theorem identDistrib_stPetersburgPayoff_snd :
    ProbabilityTheory.IdentDistrib stPetersburgPayoff stPetersburgSnd
      stPetersburgMeasure stPetersburgPairMeasure := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : stPetersburgSnd = stPetersburgPayoff ∘ Prod.snd := rfl
  rw [stPetersburgPairMeasure_def, hcomp,
    ← Measure.map_map Measurable.of_discrete measurable_snd,
    (MeasureTheory.measurePreserving_snd
      (μ := stPetersburgMeasure) (ν := stPetersburgMeasure)).map_eq]

/-- `stPetersburgFst` and `stPetersburgSnd` are identically distributed under
`stPetersburgPairMeasure`. -/
theorem identDistrib_stPetersburgFst_snd :
    ProbabilityTheory.IdentDistrib stPetersburgFst stPetersburgSnd
      stPetersburgPairMeasure stPetersburgPairMeasure :=
  identDistrib_stPetersburgPayoff_fst.symm.trans identDistrib_stPetersburgPayoff_snd

/-- Joint atom probability `P(X = 4, Y = 2) = 1 / 8` for the independent St. Petersburg pair. -/
theorem stPetersburgPairMeasure_real_four_two :
    stPetersburgPairMeasure.real {p | stPetersburgFst p = 4 ∧ stPetersburgSnd p = 2} = 1 / 8 := by
  have hset : {p : ℕ × ℕ | stPetersburgFst p = 4 ∧ stPetersburgSnd p = 2} =
      ({1} : Set ℕ) ×ˢ ({0} : Set ℕ) := by
    ext ⟨a, b⟩
    have h4 : (4 : ℝ) = stPetersburgPayoff 1 := by norm_num [stPetersburgPayoff_apply]
    have h2 : (2 : ℝ) = stPetersburgPayoff 0 := by norm_num [stPetersburgPayoff_apply]
    simp only [Set.mem_ofPred_eq, stPetersburgFst_apply, stPetersburgSnd_apply, h4, h2,
      stPetersburgPayoff_injective.eq_iff, Set.mem_prod, Set.mem_singleton_iff]
  rw [hset, measureReal_def, stPetersburgPairMeasure_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    stPetersburgMeasure_real_singleton 1, stPetersburgMeasure_real_singleton 0]
  norm_num

/-- Joint atom probability `P(X = 2, Y = 4) = 1 / 8` for the independent St. Petersburg pair. -/
theorem stPetersburgPairMeasure_real_two_four :
    stPetersburgPairMeasure.real {p | stPetersburgFst p = 2 ∧ stPetersburgSnd p = 4} = 1 / 8 := by
  have hset : {p : ℕ × ℕ | stPetersburgFst p = 2 ∧ stPetersburgSnd p = 4} =
      ({0} : Set ℕ) ×ˢ ({1} : Set ℕ) := by
    ext ⟨a, b⟩
    have h2 : (2 : ℝ) = stPetersburgPayoff 0 := by norm_num [stPetersburgPayoff_apply]
    have h4 : (4 : ℝ) = stPetersburgPayoff 1 := by norm_num [stPetersburgPayoff_apply]
    simp only [Set.mem_ofPred_eq, stPetersburgFst_apply, stPetersburgSnd_apply, h2, h4,
      stPetersburgPayoff_injective.eq_iff, Set.mem_prod, Set.mem_singleton_iff]
  rw [hset, measureReal_def, stPetersburgPairMeasure_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    stPetersburgMeasure_real_singleton 0, stPetersburgMeasure_real_singleton 1]
  norm_num

/-- Direct instantiation of `not_hasWUVS_of_discrete` on the infinite-mean St. Petersburg pair at
adjacent atoms `2` and `4` (`i = 1`, `j = 1`, with off-diagonal probabilities `1 / 8 > 0`):
`![stPetersburgFst, stPetersburgSnd]` fails weighted universal Value-at-Risk superadditivity. -/
theorem not_hasWUVS_stPetersburg_pair :
    ¬ HasWUVS stPetersburgPairMeasure ![stPetersburgFst, stPetersburgSnd] := by
  have hEnum₁ := isDiscreteEnumeration_stPetersburg.of_identDistrib
    identDistrib_stPetersburgPayoff_fst
  have hEnum₂ := isDiscreteEnumeration_stPetersburg.of_identDistrib
    identDistrib_stPetersburgPayoff_snd
  have hi : (1 : ℤ) ∈ {k : ℤ | 1 ≤ k} := by simp
  have hi1 : (1 : ℤ) + 1 ∈ {k : ℤ | 1 ≤ k} := by simp
  have hpow2 : (2 : ℝ) ^ ((1 : ℤ) + 1).toNat = 4 := by norm_num
  have hpow1 : (2 : ℝ) ^ (1 : ℤ).toNat = 2 := by norm_num
  have h10 : 0 < stPetersburgPairMeasure.real
      {p | stPetersburgFst p = (2 : ℝ) ^ ((1 : ℤ) + 1).toNat ∧
        stPetersburgSnd p = (2 : ℝ) ^ (1 : ℤ).toNat} := by
    rw [hpow2, hpow1, stPetersburgPairMeasure_real_four_two]
    norm_num
  have h01 : 0 < stPetersburgPairMeasure.real
      {p | stPetersburgFst p = (2 : ℝ) ^ (1 : ℤ).toNat ∧
        stPetersburgSnd p = (2 : ℝ) ^ ((1 : ℤ) + 1).toNat} := by
    rw [hpow1, hpow2, stPetersburgPairMeasure_real_two_four]
    norm_num
  exact not_hasWUVS_of_discrete hEnum₁ hEnum₂ hi hi1 hi hi1 h10 h01

/-- Direct instantiation of `not_inDMinus_of_discrete_nondegenerate` on the infinite-mean discrete
St. Petersburg lottery: `stPetersburgPayoff` does not belong to $\mathcal{D}^-$. -/
theorem not_inDMinus_stPetersburg :
    ¬ InDMinus stPetersburgMeasure stPetersburgPayoff :=
  not_inDMinus_of_discrete_nondegenerate isNonDegenerate_stPetersburg isDiscreteRV_stPetersburg

/-- There exists a convex combination `(1 - ε) * X + ε * Y` (`ε ∈ [0, 1]`) of independent
St. Petersburg payoffs that fails to stochastically dominate `X`. -/
theorem exists_convex_comb_not_stochasticallyLe_stPetersburg :
    ∃ ε ∈ Set.Icc (0 : ℝ) 1,
      ¬ StochasticallyLe stPetersburgPairMeasure stPetersburgPairMeasure stPetersburgFst
        (fun p ↦ (1 - ε) * stPetersburgFst p + ε * stPetersburgSnd p) :=
  exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate
    (isNonDegenerate_stPetersburg.of_identDistrib identDistrib_stPetersburgPayoff_fst)
    (isDiscreteRV_stPetersburg.of_identDistrib identDistrib_stPetersburgPayoff_fst)
    indepFun_stPetersburgFst_snd identDistrib_stPetersburgFst_snd

private theorem sum_range_half_pow_succ (k : ℕ) :
    ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Cumulative probability of `Set.Iic m` under `stPetersburgMeasure`:
`stPetersburgMeasure.real (Set.Iic m) = 1 - (1 / 2) ^ (m + 1)`. -/
theorem stPetersburgMeasure_real_Iic (m : ℕ) :
    stPetersburgMeasure.real (Set.Iic m) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
  have hset : (Set.Iic m : Set ℕ) = ↑(Finset.range (m + 1)) := by
    ext n
    simp
  rw [hset, measureReal_def, stPetersburgMeasure_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun n _ ↦ stPetersburgPMF.apply_ne_top n]
  have hsum : ∑ n ∈ Finset.range (m + 1), (stPetersburgPMF n).toReal =
      ∑ n ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (n + 1) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [stPetersburgPMF_apply, ENNReal.toReal_pow]
      norm_num
  rw [hsum, sum_range_half_pow_succ]

private theorem exists_nat_dyadic_bracket {t : ℝ} (ht : 2 ≤ t) :
    ∃ m : ℕ, (2 : ℝ) ^ (m + 1) ≤ t ∧ t < (2 : ℝ) ^ (m + 2) := by
  let S : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter fun n ↦ (2 : ℝ) ^ (n + 1) ≤ t
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    linarith [show (2 : ℝ) ^ (0 + 1) = 2 by norm_num]
  let m : ℕ := S.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  refine ⟨m, (Finset.mem_filter.mp hm_mem).2, ?_⟩
  by_contra! hge
  have hlt_nat : m + 1 < 2 ^ (m + 2) :=
    lt_trans (Nat.lt_succ_self (m + 1)) (Nat.lt_two_pow_self)
  have hle_t : ((m + 1 : ℕ) : ℝ) ≤ t := by
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hlt_nat.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast.trans hge
  have hfloor : m + 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hle_t
  have hm1_mem : m + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfloor), hge⟩
  have hm1_le : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1_mem
  omega

/-- Equal-weight stochastic dominance for the St. Petersburg pair: `stPetersburgFst` is dominated
in the usual stochastic order by `(stPetersburgFst + stPetersburgSnd) / 2`. -/
theorem stochasticallyLe_avg_stPetersburg :
    StochasticallyLe stPetersburgPairMeasure stPetersburgPairMeasure stPetersburgFst
      (fun p ↦ (stPetersburgFst p + stPetersburgSnd p) / 2) := by
  rw [stochasticallyLe_iff, ← sublevelCdf_eq_of_identDistrib identDistrib_stPetersburgPayoff_fst]
  intro t
  simp only [ProbabilityTheory.sublevelCdf_apply]
  rcases lt_or_ge t 2 with ht | ht
  · have hempty : {p : ℕ × ℕ | (stPetersburgFst p + stPetersburgSnd p) / 2 ≤ t} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h1 := two_le_stPetersburgPayoff p.1
      have h2 := two_le_stPetersburgPayoff p.2
      simp only [stPetersburgFst_apply, stPetersburgSnd_apply]
      linarith
    rw [hempty, measureReal_empty]
    exact measureReal_nonneg
  · obtain ⟨m, hm_le, ht_lt⟩ := exists_nat_dyadic_bracket ht
    have hsub_single : {n : ℕ | stPetersburgPayoff n ≤ t} = Set.Iic m := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, stPetersburgPayoff_apply]
      refine ⟨fun hn ↦ ?_, fun hn ↦
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn 1)).trans hm_le⟩
      by_contra! hgt
      have hpow : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    let B : Set (ℕ × ℕ) := Set.Iic (m + 1) ×ˢ Set.Iic (m + 1)
    let D : Set (ℕ × ℕ) := {(m + 1, m + 1)}
    have hsub_pair :
        {p : ℕ × ℕ | (stPetersburgFst p + stPetersburgSnd p) / 2 ≤ t} ⊆ B \ D := by
      rintro ⟨a, b⟩ hab
      simp only [Set.mem_ofPred_eq, stPetersburgFst_apply, stPetersburgSnd_apply,
        stPetersburgPayoff_apply] at hab
      have hsum_lt : (2 : ℝ) ^ (a + 1) + (2 : ℝ) ^ (b + 1) < (2 : ℝ) ^ (m + 3) := by
        have hpow_succ : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by ring
        linarith
      have ha_le : a ≤ m + 1 := by
        by_contra! ha_gt
        have ha_pow : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (a + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hb_pos : 0 < (2 : ℝ) ^ (b + 1) := by positivity
        linarith
      have hb_le : b ≤ m + 1 := by
        by_contra! hb_gt
        have hb_pow : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (b + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have ha_pos : 0 < (2 : ℝ) ^ (a + 1) := by positivity
        linarith
      refine ⟨⟨ha_le, hb_le⟩, ?_⟩
      rintro hpair
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      linarith
    let q : ℝ := (1 / 2 : ℝ) ^ (m + 2)
    have hB_real : stPetersburgPairMeasure.real B = (1 - q) * (1 - q) := by
      rw [measureReal_def, stPetersburgPairMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, stPetersburgMeasure_real_Iic (m + 1)]
    have hD_real : stPetersburgPairMeasure.real D = q * q := by
      have hD_prod : D = ({m + 1} : Set ℕ) ×ˢ ({m + 1} : Set ℕ) := by
        ext ⟨a, b⟩
        simp [D]
      rw [hD_prod, measureReal_def, stPetersburgPairMeasure_def, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, stPetersburgMeasure_real_singleton (m + 1)]
    have hDB : D ⊆ B := by
      rintro ⟨a, b⟩ hab
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨Set.mem_Iic.mpr le_rfl, Set.mem_Iic.mpr le_rfl⟩
    have hunion : stPetersburgPairMeasure.real (B \ D) + stPetersburgPairMeasure.real D =
        stPetersburgPairMeasure.real B := by
      rw [← measureReal_union disjoint_sdiff_self_left (measurableSet_singleton _),
        Set.sdiff_union_of_subset hDB]
    have hdiff_eq : stPetersburgPairMeasure.real (B \ D) =
        stPetersburgMeasure.real (Set.Iic m) := by
      rw [stPetersburgMeasure_real_Iic m]
      have h2q : (1 / 2 : ℝ) ^ (m + 1) = 2 * q := by
        dsimp only [q]
        ring
      linarith [hunion, hB_real, hD_real, h2q]
    rw [hsub_single, ← hdiff_eq]
    exact measureReal_mono hsub_pair

/-- Unweighted universal Value-at-Risk superadditivity (`HasUVS`) holds for the independent
identically distributed St. Petersburg pair `![stPetersburgFst, stPetersburgSnd]`, in sharp
contrast with `not_hasWUVS_stPetersburg_pair`. -/
theorem hasUVS_stPetersburg_pair :
    HasUVS stPetersburgPairMeasure ![stPetersburgFst, stPetersburgSnd] :=
  (hasUVS_pair_identDistrib_iff_stochasticallyLe_avg identDistrib_stPetersburgFst_snd).mpr
    stochasticallyLe_avg_stPetersburg

/-- Consolidated intended-domain summary for the St. Petersburg lottery: `stPetersburgPayoff` is a
discrete, non-degenerate, non-integrable (infinite-mean) random variable whose independent pair
satisfies equal-weight `HasUVS` while failing weighted `HasWUVS` and membership in
$\mathcal{D}^-$. -/
theorem stPetersburg_summary :
    IsDiscreteRV stPetersburgMeasure stPetersburgPayoff ∧
      IsNonDegenerate stPetersburgMeasure stPetersburgPayoff ∧
      ¬ Integrable stPetersburgPayoff stPetersburgMeasure ∧
      ProbabilityTheory.IndepFun stPetersburgFst stPetersburgSnd stPetersburgPairMeasure ∧
      ProbabilityTheory.IdentDistrib stPetersburgFst stPetersburgSnd
        stPetersburgPairMeasure stPetersburgPairMeasure ∧
      HasUVS stPetersburgPairMeasure ![stPetersburgFst, stPetersburgSnd] ∧
      ¬ HasWUVS stPetersburgPairMeasure ![stPetersburgFst, stPetersburgSnd] ∧
      ¬ InDMinus stPetersburgMeasure stPetersburgPayoff :=
  ⟨isDiscreteRV_stPetersburg,
    isNonDegenerate_stPetersburg,
    not_integrable_stPetersburg,
    indepFun_stPetersburgFst_snd,
    identDistrib_stPetersburgFst_snd,
    hasUVS_stPetersburg_pair,
    not_hasWUVS_stPetersburg_pair,
    not_inDMinus_stPetersburg⟩

end StPetersburgLottery

end Papers.arxiv_2609_26398
